// v4c candidate: v3e + wider RRR portfolio, two-phase, NO dg gate on attempt 2,
// global extra budget. Fixes v4b's starvation bug (set E regressed 900k->800k
// because D/E-i008-class deep plateaus ate the whole extra budget before a
// near-miss puzzle's attempt 2 could run).
// Phase 1: attempt 1 (beta 0.7, seed 12345, cap 4500) on every puzzle, as v3e.
// Phase 2: attempt 2 (seed 1, cap 3500) on unsolved puzzles, NEAR-MISS FIRST
// (ascending final dg), then attempt 3 (seed 777, cap 3500) in the same order.
// Attempts 2+3 share one global budget of 8000 iterations (iteration-counted,
// deterministic). Attempt 1 is never starved.
// Why no dg gate: dg does not predict solvability (D-i009: seed-12345 dg 482,
// seed 1 solves at iter 3496; D-i010: dg 248, seed 777 solves at iter 3727;
// t001: dg 120, seeds 1 and 55555 solve). Seeds are lottery tickets; the
// portfolio {12345, 1, 777} is what lifts set D 800k -> 900k. A-i010 resists
// 5 seeds; B-i008 and E-i008 resist 12345/1/777/55555.
import { readFileSync as a, writeFileSync as b, readdirSync as c, mkdirSync as d } from 'node:fs';
let I = process.env.MAKEFUN_INPUT_DIR || '/input', O = process.env.MAKEFUN_OUTPUT_DIR || '/output';
let X = 8000;
let PZ = [];
for (let id of c(I).sort()) {
  let t = a(I + '/' + id + '/puzzle.txt', 'utf8').trim().split('\n');
  let [W, H] = t[0].split(' ').map(Number);
  let q = l => l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number);
  let R = t.slice(1, 1 + H).map(q), C = t.slice(1 + H, 1 + H + W).map(q);
  let K = 0; for (let x of R) K = Math.max(K, x.length); for (let x of C) K = Math.max(K, x.length);
  let L = Math.max(W, H), S = (L + 1) * (K + 1);
  let N = W * H, r = new Float64Array(N), u = new Float64Array(N), p = new Uint8Array(N), v = new Uint8Array(N);
  let xr = new Float64Array(W), xc = new Float64Array(H), or = new Uint8Array(W), oc = new Uint8Array(H);
  let s, e;
  let rnd = () => (s |= 0, s = s + 0x6D2B79F5 | 0, e = Math.imul(s ^ s >>> 15, 1 | s), e = e + Math.imul(e ^ e >>> 7, 61 | e) ^ e, ((e ^ e >>> 14) >>> 0) / 4294967296);
  let A = new Float64Array(S), F = new Float64Array(L + 1);
  // project line x[0..n) with clue g into out (single-array DP)
  let pj = (x, n, g, out) => {
    let k = g.length, w = K + 1;
    A.fill(1 / 0, 0, (n + 1) * w); A[0] = 0;
    for (let i = 0; i < n; i++) F[i + 1] = F[i] + (1 - x[i]) * (1 - x[i]);
    for (let i = 1; i <= n; i++) {
      let c = x[i - 1] * x[i - 1], e = (i - 1) * w, f = i * w;
      for (let j = 0; j <= k; j++) {
        let y = A[e + j];
        if (j) { let l = g[j - 1], s = i - 1 - l; if (s >= 0) { let z = A[s * w + j - 1] + (F[i - 1] - F[s]); if (z < y) y = z; } }
        y += c;
        if (y < A[f + j]) A[f + j] = y;
      }
    }
    let l = g[k - 1], m = A[n * w + k], b = 0;
    if (k) { let z = A[(n - l) * w + k - 1] + (F[n] - F[n - l]); if (z < m) { m = z; b = 1; } }
    for (let t = 0; t < n; t++) out[t] = 0;
    let i = n, j = k;
    if (b) { for (let t = n - l; t < n; t++) out[t] = 1; i = n - l; j = k - 1; }
    while (i > 0) {
      let c = x[i - 1] * x[i - 1];
      if (A[i * w + j] === A[(i - 1) * w + j] + c) { out[i - 1] = 0; i--; }
      else { let l = g[j - 1]; for (let t = i - 1 - l; t < i - 1; t++) out[t] = 1; i = i - 1 - l; j--; }
    }
  };
  // One RRR attempt; returns iterations run. Updates p, v, and Z.done/Z.dg.
  let Z = { id, W, H, p, done: 0, dg: 0 };
  let done = 0, dg = 0;
  let att = (seed, cap) => {
    s = seed;
    for (let i = 0; i < N; i++) r[i] = u[i] = rnd();
    let it = 0;
    for (it = 0; it < cap && !done; it++) {
      for (let y = 0; y < H; y++) { for (let x = 0; x < W; x++) xr[x] = r[y * W + x]; pj(xr, W, R[y], or); for (let x = 0; x < W; x++) p[y * W + x] = or[x]; }
      for (let x = 0; x < W; x++) { for (let y = 0; y < H; y++) xc[y] = u[y * W + x]; pj(xc, H, C[x], oc); for (let y = 0; y < H; y++) v[y * W + x] = oc[y]; }
      let ag = 1;
      for (let i = 0; i < N; i++) if (p[i] !== v[i]) ag = 0;
      if (ag) done = 1;
      else for (let i = 0; i < N; i++) { let m = ((2 * p[i] - r[i]) + (2 * v[i] - u[i])) / 2; r[i] += .7 * (m - p[i]); u[i] += .7 * (m - v[i]); }
    }
    dg = 0; for (let i = 0; i < N; i++) if (p[i] !== v[i]) dg++;
    Z.done = done; Z.dg = dg;
    return it;
  };
  Z.att = att;
  att(12345, 4500);
  PZ.push(Z);
}
// Phase 2: extra attempts, near-miss first (ascending dg, puzzle order breaks ties).
let ord = PZ.filter(z => !z.done).sort((a, b) => (a.dg - b.dg) || (a.id < b.id ? -1 : 1));
for (let z of ord) { if (!X) break; if (z.done) continue; let cap = Math.min(3500, X); X -= z.att(1, cap); }
for (let z of ord) { if (!X) break; if (z.done) continue; let cap = Math.min(3500, X); X -= z.att(777, cap); }
for (let z of PZ) {
  let o = '';
  for (let y = 0; y < z.H; y++) { for (let x = 0; x < z.W; x++) o += z.p[y * z.W + x] ? '#' : '.'; o += '\n'; }
  d(O + '/' + z.id, { recursive: true });
  b(O + '/' + z.id + '/solution.txt', o);
}
