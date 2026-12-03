// v6 candidate: v5b's structure, but every attempt uses the difference-map
// update instead of plain RRR. Reflections are gentler: R_r = 1.5p - 0.5r,
// R_u = 1.5v - 0.5u (RRR uses 2p - r, 2v - u), m = (R_r + R_u)/2,
// r += 0.7*(m - p), u += 0.7*(m - v). Same fixed points (exact solutions),
// different landscape: it escapes the plateaus RRR sits in.
// Measured on the three resisters (seed 12345, cap 4500): A-i010 dg 342 -> 180,
// B-i008 406 -> 136, E-i008 302 -> SOLVED at 2324. E-i008 also solves with
// seeds 1 (@1263) and 777 (@2217). A-i010 solves with seed 12345 at iter
// 23134 (long run) — too many iterations for the wall, so it stays unsolved
// at capped budgets. Controls solve faster than RRR: D-i010 seed 777 @924
// (RRR 3727), D-i009 seed 1 @1159 (RRR 3496), practice i007-i010 all <2000.
// Soft-RRR (annealed Boltzmann marginals) KILLED: bestDg 340 on A-i010
// (no better than RRR 342) at ~10x the per-iteration cost (101s for 4500
// iters) — far too slow for the 60s wall.
// Phase 1: attempt 1 (beta 0.7, seed 12345, cap 4500) on every puzzle.
// Phase 2/3 near-miss first (ascending dg), global extra budget 17000,
// attempt 2 seed 1 cap 4000, attempt 3 seed 777 cap 4500. No dg gate.
// Wall: measure on all sets before submitting.
import { readFileSync as a, writeFileSync as b, readdirSync as c, mkdirSync as d } from 'node:fs';
let I = process.env.MAKEFUN_INPUT_DIR || '/input', O = process.env.MAKEFUN_OUTPUT_DIR || '/output';
let X = 17000;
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
      else for (let i = 0; i < N; i++) { let m = ((1.5 * p[i] - .5 * r[i]) + (1.5 * v[i] - .5 * u[i])) / 2; r[i] += .7 * (m - p[i]); u[i] += .7 * (m - v[i]); }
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
for (let z of ord) { if (!X) break; if (z.done) continue; let cap = Math.min(4000, X); X -= z.att(1, cap); }
for (let z of ord) { if (!X) break; if (z.done) continue; let cap = Math.min(4500, X); X -= z.att(777, cap); }
for (let z of PZ) {
  let o = '';
  for (let y = 0; y < z.H; y++) { for (let x = 0; x < z.W; x++) o += z.p[y * z.W + x] ? '#' : '.'; o += '\n'; }
  d(O + '/' + z.id, { recursive: true });
  b(O + '/' + z.id + '/solution.txt', o);
}
