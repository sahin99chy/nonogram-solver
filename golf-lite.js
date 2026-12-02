// Golfed minimal RRR nonogram solver (standalone test version).
// Imports are at top for testing; the submitted payload strips them (the
// loader provides a,b,c,d). RRR, A/B projection DP, beta=0.7, seed 12345,
// single attempt, cap 3000 iters per puzzle. Deterministic.
import { readFileSync as a, writeFileSync as b, readdirSync as c, mkdirSync as d } from 'node:fs';
let I = process.env.MAKEFUN_INPUT_DIR || '/input', O = process.env.MAKEFUN_OUTPUT_DIR || '/output';
for (let id of c(I).sort()) {
  let t = a(I + '/' + id + '/puzzle.txt', 'utf8').trim().split('\n');
  let [W, H] = t[0].split(' ').map(Number);
  let q = l => l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number);
  let R = t.slice(1, 1 + H).map(q), C = t.slice(1 + H, 1 + H + W).map(q);
  let K = 0; for (let x of R) K = Math.max(K, x.length); for (let x of C) K = Math.max(K, x.length);
  let L = Math.max(W, H), S = (L + 1) * (K + 1);
  let N = W * H, r = new Float64Array(N), u = new Float64Array(N), p = new Uint8Array(N), v = new Uint8Array(N);
  let xr = new Float64Array(W), xc = new Float64Array(H), or = new Uint8Array(W), oc = new Uint8Array(H);
  let s = 12345, e;
  let rnd = () => (s |= 0, s = s + 0x6D2B79F5 | 0, e = Math.imul(s ^ s >>> 15, 1 | s), e = e + Math.imul(e ^ e >>> 7, 61 | e) ^ e, ((e ^ e >>> 14) >>> 0) / 4294967296);
  for (let i = 0; i < N; i++) r[i] = u[i] = rnd();
  let done = 0;
  // project line x[0..n) with clue g into out (verbatim rrr2 projectAB)
  let A2 = new Float64Array(S), B2 = new Float64Array(S), PA2 = new Int8Array(S), P12 = new Float64Array(L + 1);
  let pj = (x, n, g, out) => {
    let k = g.length, Wk = K + 1, span = (n + 1) * Wk;
    A2.fill(Infinity, 0, span); B2.fill(Infinity, 0, span); A2[0] = 0; P12[0] = 0;
    for (let i = 0; i < n; i++) { const xi = x[i]; P12[i + 1] = P12[i] + (1 - xi) * (1 - xi); }
    for (let i = 0; i < n; i++) {
      const xi = x[i], c0 = xi * xi, base = i * Wk, nxt = (i + 1) * Wk;
      for (let j = 0; j <= k; j++) {
        const a = A2[base + j];
        if (a !== Infinity) {
          const v = a + c0;
          if (v < A2[nxt + j]) { A2[nxt + j] = v; PA2[nxt + j] = 0; }
          if (j < k) { const len = g[j]; if (i + len <= n) { const bi = (i + len) * Wk + (j + 1), bv = a + (P12[i + len] - P12[i]); if (bv < B2[bi]) B2[bi] = bv; } }
        }
        if (j >= 1) { const b = B2[base + j]; if (b !== Infinity) { const v = b + c0; if (v < A2[nxt + j]) { A2[nxt + j] = v; PA2[nxt + j] = 1; } } }
      }
    }
    const last = n * Wk + k;
    let inB;
    if (A2[last] <= B2[last]) inB = false; else inB = true;
    for (let t = 0; t < n; t++) out[t] = 0;
    let i = n, j = k;
    while (i > 0) {
      if (inB) { const len = g[j - 1]; for (let t = i - len; t < i; t++) out[t] = 1; i -= len; j -= 1; inB = false; }
      else { const pr = PA2[i * Wk + j]; out[i - 1] = 0; i -= 1; if (pr === 1) inB = true; }
    }
  };
  for (let it = 0; it < 3000 && !done; it++) {
    for (let y = 0; y < H; y++) { for (let x = 0; x < W; x++) xr[x] = r[y * W + x]; pj(xr, W, R[y], or); for (let x = 0; x < W; x++) p[y * W + x] = or[x]; }
    for (let x = 0; x < W; x++) { for (let y = 0; y < H; y++) xc[y] = u[y * W + x]; pj(xc, H, C[x], oc); for (let y = 0; y < H; y++) v[y * W + x] = oc[y]; }
    let ag = 1;
    for (let i = 0; i < N; i++) if (p[i] !== v[i]) ag = 0;
    if (ag) done = 1;
    else for (let i = 0; i < N; i++) { let m = ((2 * p[i] - r[i]) + (2 * v[i] - u[i])) / 2; r[i] += .7 * (m - p[i]); u[i] += .7 * (m - v[i]); }
  }
  let o = '';
  for (let y = 0; y < H; y++) { for (let x = 0; x < W; x++) o += p[y * W + x] ? '#' : '.'; o += '\n'; }
  d(O + '/' + id, { recursive: true });
  b(O + '/' + id + '/solution.txt', o);
}
