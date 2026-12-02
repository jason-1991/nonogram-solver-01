import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

function lineInfo(s, blocks) {
  const n = s.length, m = blocks.length;
  const ce = new Uint8Array(n), cf = new Uint8Array(n);
  for (let i = 0; i < n; i++) { ce[i] = s[i] !== 1 ? 1 : 0; cf[i] = s[i] !== 0 ? 1 : 0; }
  const pe = new Int32Array(n + 1), pf = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) { pe[i + 1] = pe[i] + (1 - ce[i]); pf[i + 1] = pf[i] + (1 - cf[i]); }
  const segE = (a, b) => pe[b] - pe[a] === 0;
  const segF = (a, b) => pf[b] - pf[a] === 0;
  const L = new Uint8Array((m + 1) * (n + 1)), R = new Uint8Array((m + 1) * (n + 1));
  L[0] = 1;
  for (let i = 1; i <= n; i++) L[i] = L[i - 1] && ce[i - 1] ? 1 : 0;
  for (let j = 1; j <= m; j++) {
    const b = blocks[j - 1];
    for (let i = 0; i <= n; i++) {
      let v = 0;
      if (i > 0 && ce[i - 1] && L[j * (n + 1) + i - 1]) v = 1;
      const t = i - b;
      if (!v && t >= 0 && segF(t, i) && (t === 0 ? L[(j - 1) * (n + 1)] : ce[t - 1] && L[(j - 1) * (n + 1) + t - 1])) v = 1;
      L[j * (n + 1) + i] = v;
    }
  }
  R[m * (n + 1) + n] = 1;
  for (let i = n - 1; i >= 0; i--) R[m * (n + 1) + i] = ce[i] && R[m * (n + 1) + i + 1] ? 1 : 0;
  for (let j = m - 1; j >= 0; j--) {
    const b = blocks[j];
    for (let i = n; i >= 0; i--) {
      let v = 0;
      if (i < n && ce[i] && R[j * (n + 1) + i + 1]) v = 1;
      const e = i + b;
      if (!v && e <= n && segF(i, e) && (e === n ? R[(j + 1) * (n + 1) + n] : ce[e] && R[(j + 1) * (n + 1) + e + 1])) v = 1;
      R[j * (n + 1) + i] = v;
    }
  }
  if (!L[m * (n + 1) + n]) return null;
  const canF = new Uint8Array(n), canE = new Uint8Array(n);
  for (let i = 0; i < n; i++) {
    if (ce[i]) {
      for (let j = 0; j <= m; j++) if (L[j * (n + 1) + i] && R[j * (n + 1) + i + 1]) { canE[i] = 1; break; }
    }
    if (cf[i]) {
      outer: for (let j = 0; j < m; j++) {
        const b = blocks[j];
        for (let t = Math.max(0, i - b + 1); t <= i && t + b <= n; t++) {
          if (!segF(t, t + b)) continue;
          const left = t === 0 ? L[j * (n + 1)] : ce[t - 1] && L[j * (n + 1) + t - 1];
          if (!left) continue;
          const e = t + b;
          const right = e === n ? R[(j + 1) * (n + 1) + n] : ce[e] && R[(j + 1) * (n + 1) + e + 1];
          if (right) { canF[i] = 1; break outer; }
        }
      }
    }
  }
  return [canF, canE];
}

function parsePuzzle(text) {
  const lines = text.split('\n');
  const [w, h] = lines[0].trim().split(/\s+/).map(Number);
  const take = (idx) => {
    const t = (lines[idx] || '').trim();
    return t === '' ? [] : t.split(/\s+/).map(Number);
  };
  const rows = [], cols = [];
  for (let i = 0; i < h; i++) rows.push(take(1 + i));
  for (let j = 0; j < w; j++) cols.push(take(1 + h + j));
  return { w, h, rows, cols };
}

let work = 0;
let workCap = Infinity;

// propagate with dirty-line queue; grid g mutated; returns false on contradiction.
// lines: rows 0..h-1, cols h..h+w-1. seedAll=true to enqueue every line.
function propagate(p, g, queue) {
  const { w, h, rows, cols } = p;
  const inQ = new Uint8Array(h + w);
  const q = [];
  const push = (ln) => { if (!inQ[ln]) { inQ[ln] = 1; q.push(ln); } };
  for (const ln of queue) push(ln);
  const line = new Int8Array(Math.max(w, h));
  while (q.length) {
    const ln = q.pop(); inQ[ln] = 0;
    const isRow = ln < h;
    const len = isRow ? w : h;
    const clue = isRow ? rows[ln] : cols[ln - h];
    for (let i = 0; i < len; i++) line[i] = isRow ? g[ln * w + i] : g[i * w + ln - h];
    work += len;
    if (work > workCap) return true;
    const info = lineInfo(line.subarray(0, len), clue);
    if (!info) return false;
    const [canF, canE] = info;
    for (let i = 0; i < len; i++) {
      const idx = isRow ? ln * w + i : i * w + ln - h;
      if (g[idx] === -1) {
        if (!canF[i] && !canE[i]) return false;
        if (!canF[i]) { g[idx] = 0; push(isRow ? h + i : i); }
        else if (!canE[i]) { g[idx] = 1; push(isRow ? h + i : i); }
      }
    }
  }
  return true;
}

let pool = 40_000_000;
function solve(p, budget) {
  work = 0; workCap = Math.min(budget, pool);
  const { w, h } = p;
  const all = [];
  for (let i = 0; i < h + w; i++) all.push(i);
  const dfs = (g, seed) => {
    if (work > workCap) return null;
    if (!propagate(p, g, seed)) return null;
    // choose the line with fewest unknowns (>=1); branch on its first unknown cell
    let bestUnk = Infinity, bestCell = -1;
    for (let y = 0; y < h; y++) {
      let unk = 0, first = -1;
      for (let x = 0; x < w; x++) if (g[y * w + x] === -1) { unk++; if (first < 0) first = y * w + x; }
      if (unk && unk < bestUnk) { bestUnk = unk; bestCell = first; }
    }
    for (let x = 0; x < w; x++) {
      let unk = 0, first = -1;
      for (let y = 0; y < h; y++) if (g[y * w + x] === -1) { unk++; if (first < 0) first = y * w + x; }
      if (unk && unk < bestUnk) { bestUnk = unk; bestCell = first; }
    }
    if (bestCell === -1) return g;
    for (const v of [1, 0]) {
      const g2 = Int8Array.from(g);
      g2[bestCell] = v;
      const r = dfs(g2, [(bestCell / w) | 0, h + (bestCell % w)]);
      if (r) return r;
      if (work > workCap) return null;
    }
    return null;
  };
  const r = dfs(new Int8Array(w * h).fill(-1), all);
  pool -= work;
  return r;
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const DEBUG = !!process.env.NONO_DEBUG;
for (const id of readdirSync(I).sort()) {
  const p = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const t0 = Date.now();
  const solved = solve(p, 12_000_000);
  if (DEBUG) console.error(id, p.w + 'x' + p.h, solved ? 'SOLVED' : 'FAILED', 'work=' + work, (Date.now() - t0) + 'ms');
  const g = solved ?? new Int8Array(p.w * p.h).fill(0);
  let out = '';
  for (let y = 0; y < p.h; y++) {
    for (let x = 0; x < p.w; x++) out += g[y * p.w + x] === 1 ? '#' : '.';
    out += '\n';
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), out);
}
