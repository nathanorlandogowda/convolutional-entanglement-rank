# Thm 2 (quaternary): B Omega_Q B^* = conj(G) (+) G, G = H(D) conj(H(1/D))^T, and rank Omega_Q = 2 rank_{F4(D)} G.
# Thm 3 (Toeplitz): |rank_F2 T_L(Omega) - L rho| bounded. Exact arithmetic throughout. Run: python -I thm23_check.py
import random, itertools, warnings; warnings.filterwarnings("ignore")
import os; TOOL = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cc_check.py")
exec(open(TOOL).read().split("# --- Corollary (b)")[0])
random.seed(17)
# ---- GF(4) = {0,1,w,w^2} as ints 0..3 (bit0 = 1, bit1 = w), w^2 = w + 1
def g4m(x, y):
    a, b = x & 1, x >> 1; c, d = y & 1, y >> 1
    return ((a & c) ^ (b & d)) | (((a & d) ^ (b & c) ^ (b & d)) << 1)
def g4c(x): return g4m(x, x)                      # Frobenius
def g4tr(x): return (x ^ g4c(x)) & 1              # trace in {0,1}
W, WB = 2, 3
# symbolic part: trace form of gamma^{-1}(z|x) = w x + wb z equals z1 x2 + x1 z2 for all bits
gi = lambda z, x: (g4m(W, x) ^ g4m(WB, z))
assert all(g4tr(g4m(gi(z1, x1), g4c(gi(z2, x2)))) == (z1 & x2) ^ (x1 & z2) for z1, x1, z2, x2 in itertools.product((0, 1), repeat=4))
def mm2(A, B): return [[g4m(A[i][0], B[0][j]) ^ g4m(A[i][1], B[1][j]) for j in range(2)] for i in range(2)]
Bm = [[1, WB], [1, W]]; Bs = [[g4c(Bm[j][i]) for j in range(2)] for i in range(2)]
assert mm2(mm2(Bm, [[1, WB], [W, 1]]), Bs) == [[0, 0], [0, 1]] and mm2(mm2(Bm, [[1, W], [WB, 1]]), Bs) == [[1, 0], [0, 0]]
assert mm2([[1, WB], [1, W]], [[1, 1], [W, WB]]) and (g4m(1, W) ^ g4m(WB, 1)) == 1   # det B = w + wb = 1
print("symbolic: trace-symplectic identity (16 cases), two 2x2 congruences, det B = 1: OK")
# ---- Laurent polys over GF(4): dict exp -> elem
def padd(p, q):
    r = dict(p)
    for e, v in q.items():
        r[e] = r.get(e, 0) ^ v
        if r[e] == 0: del r[e]
    return r
def pmul4(p, q):
    r = {}
    for e1, v1 in p.items():
        for e2, v2 in q.items():
            r = padd(r, {e1 + e2: g4m(v1, v2)})
    return r
def pconj_rev(p): return {-e: g4c(v) for e, v in p.items()}   # conj(f(1/D))
def pfrob(p): return {e: g4c(v) for e, v in p.items()}
def pscal(c, p): return {e: g4m(c, v) for e, v in p.items() if g4m(c, v)}
def matmul4(A, B): return [[ (lambda acc: acc)(__import__('functools').reduce(padd, [pmul4(A[i][k], B[k][j]) for k in range(len(B))], {})) for j in range(len(B[0]))] for i in range(len(A))]
def to_R(p):                                   # GF(2)-valued Laurent dict -> R
    assert all(v in (0, 1) for v in p.values()); return lp(*[e for e, v in p.items() if v])
def rankK(M):                                  # rank over F2(D) by exact elimination
    M = [row[:] for row in M]; rk = 0; n, m = len(M), len(M[0])
    for c in range(m):
        p = next((r for r in range(rk, n) if not (M[r][c] == ZERO)), None)
        if p is None: continue
        M[rk], M[p] = M[p], M[rk]; iv = M[rk][c].inv()
        for r in range(n):
            if r != rk and not (M[r][c] == ZERO):
                f = M[r][c] * iv; M[r] = [M[r][k] + f * M[rk][k] for k in range(m)]
        rk += 1
    return rk
def realify(G):                                # GF(4)(D) matrix -> F2(D) matrix of left mult (basis 1, w)
    r = len(G); c = len(G[0]); out = [[ZERO] * (2 * c) for _ in range(2 * r)]
    for i in range(r):
        for j in range(c):
            g0 = {e: v & 1 for e, v in G[i][j].items() if v & 1}; g1 = {e: v >> 1 for e, v in G[i][j].items() if v >> 1}
            # (a + b w) * g  with g = g0 + g1 w: real block [[g0, g1], [g1, g0 + g1]] acting on row vectors (a, b)
            out[2*i][2*j], out[2*i][2*j+1] = to_R(g0), to_R(g1)
            out[2*i+1][2*j], out[2*i+1][2*j+1] = to_R(g1), to_R(padd(g0, g1))
    return out
def randpoly4(deg): return {e: v for e in range(deg + 1) if (v := random.randrange(4))}
fails = 0; tested = 0; ranks = {}
for trial in range(120):
    r = random.choice([1, 2, 3]); n = random.choice([1, 2, 3, 4]); dg = random.choice([1, 2, 3])
    H = [[randpoly4(dg) for _ in range(n)] for _ in range(r)]
    if trial % 4 == 0 and r >= 2: H[1] = [pmul4(randpoly4(1), h) for h in H[0]]        # dependent rows
    if trial % 6 == 1: H = [[pmul4({0: 1, 1: W}, h) for h in row] for row in H]        # common factors
    rows4 = [[pscal(W, h) for h in row] for row in H] + [[pscal(WB, h) for h in row] for row in H]
    zx = [([{e: v & 1 for e, v in f.items() if v & 1} for f in row],                     # gamma: a + b w -> (z|x) = (a|a+b)
           [{e: (v & 1) ^ (v >> 1) for e, v in f.items() if (v & 1) ^ (v >> 1)} for f in row]) for row in rows4]
    def ssp(i, j):                              # binary shifted symplectic product z_i x_j(1/D) + x_i z_j(1/D)
        acc = {}
        for k in range(n):
            acc = padd(acc, pmul4(zx[i][0][k], pconj_rev(zx[j][1][k]))); acc = padd(acc, pmul4(zx[i][1][k], pconj_rev(zx[j][0][k])))
        return acc
    OmQ = [[ssp(i, j) for j in range(2 * r)] for i in range(2 * r)]
    G = matmul4(H, [[pconj_rev(H[i][k]) for i in range(r)] for k in range(n)])
    Gb = [[pfrob(x) for x in row] for row in G]
    Bfull = [[{0: Bm[a][b]} if i == j and Bm[a][b] else {} for b in range(2) for j in range(r)] for a in range(2) for i in range(r)]
    Bstar = [[{0: g4c(Bm[b][a])} if i == j and Bm[b][a] else {} for b in range(2) for j in range(r)] for a in range(2) for i in range(r)]
    lhs = matmul4(matmul4(Bfull, OmQ), Bstar)
    rhs = [[Gb[i][j] if (i < r and j < r) else (G[i - r][j - r] if (i >= r and j >= r) else {}) for j in range(2 * r)] for i in range(2 * r)]
    ok_cong = lhs == rhs
    rq = rankK([[to_R(x) for x in row] for row in OmQ]); rg2 = rankK(realify(G))
    ok_rank = (rq == rg2) and rg2 % 2 == 0
    tested += 1; fails += (not ok_cong) + (not ok_rank); ranks[(rq, rg2 // 2)] = ranks.get((rq, rg2 // 2), 0) + 1
print(f"Thm 2 random F4[D] tests: {tested} codes, congruence B Om_Q B* = conj(G)+G exact and rank Om_Q = 2 rank_F4(D) G; failures = {fails}")
print("   (rank Om_Q, rank_F4 G) counts:", dict(sorted(ranks.items())))
# ---------------- Theorem 3: Toeplitz truncations ----------------
def rank_gf2(rows):                            # rows as python ints
    rows = [x for x in rows if x]; rk = 0
    while rows:
        piv = max(rows); hb = piv.bit_length() - 1; rows.remove(piv); rk += 1
        rows = [x ^ piv if x >> hb & 1 else x for x in rows]; rows = [x for x in rows if x]
    return rk
def omega_from_H(Z, X):                        # Z, X: r x n lists of exponent-sets (binary Laurent polys); returns dict-matrix
    r, n = len(Z), len(Z[0])
    def sp_(i, j):
        acc = {}
        for k in range(n):
            for a in Z[i][k]:
                for b in X[j][k]: acc[a - b] = acc.get(a - b, 0) ^ 1
            for a in X[i][k]:
                for b in Z[j][k]: acc[a - b] = acc.get(a - b, 0) ^ 1
        return {e for e, v in acc.items() if v}
    return [[sp_(i, j) for j in range(r)] for i in range(r)]
def trunc_rank(Om, L, periodic):
    r = len(Om); rows = []
    for s in range(L):
        for i in range(r):
            x = 0
            for t in range(L):
                for j in range(r):
                    bit = 0
                    for k in Om[i][j]:
                        if (periodic and (s - t - k) % L == 0) or (not periodic and s - t == k): bit ^= 1
                    if bit: x |= 1 << (t * r + j)
            rows.append(x)
    return rank_gf2(rows)
worst = []; random.seed(5)
for trial in range(40):
    r = random.choice([1, 2, 3, 4]); n = random.choice([1, 2, 3]); dg = random.choice([1, 2, 3])
    Z = [[{e for e in range(dg + 1) if random.random() < .45} for _ in range(n)] for _ in range(r)]
    X = [[{e for e in range(dg + 1) if random.random() < .45} for _ in range(n)] for _ in range(r)]
    if trial % 3 == 0 and r >= 2: Z[1], X[1] = [set(s) for s in Z[0]], [set(s) for s in X[0]]   # force rank deficiency
    Om = omega_from_H(Z, X)
    m = max([abs(e) for row in Om for s in row for e in s] + [0])
    rho = rankK([[lp(*sorted(s)) for s in row] for row in Om])
    devs_o, devs_p = [], []
    for L in range(2 * m + 1, 2 * m + 41, 3):
        devs_o.append(trunc_rank(Om, L, False) - L * rho); devs_p.append(trunc_rank(Om, L, True) - L * rho)
    worst.append((max(map(abs, devs_o)), max(map(abs, devs_p)), m, r, rho, devs_o[-3:], devs_p[-3:]))
mo = max(w[0] for w in worst); mp = max(w[1] for w in worst)
ratio_o = max(w[0] / max(1, w[2] * w[3]) for w in worst); ratio_p = max(w[1] / max(1, w[2] * w[3]) for w in worst)
print(f"Thm 3: 40 random codes, L from 2m+1 to 2m+40: max|rank_open - L rho| = {mo}, max|rank_per - L rho| = {mp}")
print(f"   max deviation / (m r): open {ratio_o:.2f}, periodic {ratio_p:.2f}  (paper's constants C=8Mr+2M rho, +2rm)")
print("   tail deviations (last 3 L) for 5 codes [open],[per]:", [(w[5], w[6]) for w in worst[:5]])
