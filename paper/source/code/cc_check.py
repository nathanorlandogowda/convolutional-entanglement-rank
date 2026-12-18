# Independent check of the convolutional-codes examples. Polynomials over GF(2) are Python ints (bit i = coeff of D^i);
# rational functions are reduced (num, den) pairs. Factoring via sympy only for reporting.
import sympy as sp
from functools import reduce
def pdeg(a): return a.bit_length() - 1
def pmul(a, b):
    r = 0
    while b:
        if b & 1: r ^= a
        a <<= 1; b >>= 1
    return r
def pdivmod(a, b):
    q = 0; db = pdeg(b)
    while a and pdeg(a) >= db:
        s = pdeg(a) - db; q ^= 1 << s; a ^= b << s
    return q, a
def pgcd(a, b):
    while b: a, b = b, pdivmod(a, b)[1]
    return a
def prev(a, d=None):            # D^d * a(1/D)
    d = pdeg(a) if d is None else d
    return int(format(a, f'0{d+1}b')[::-1], 2)
class R:                         # element of GF(2)(D)
    def __init__(s, n, d=1):
        assert d != 0
        g = pgcd(n, d) if n else d
        s.n, s.d = (pdivmod(n, g)[0], pdivmod(d, g)[0]) if n else (0, 1)
    def __add__(s, o): return R(pmul(s.n, o.d) ^ pmul(o.n, s.d), pmul(s.d, o.d))
    def __mul__(s, o): return R(pmul(s.n, o.n), pmul(s.d, o.d))
    def inv(s): return R(s.d, s.n)
    def __truediv__(s, o): return s * o.inv()
    def __eq__(s, o): return pmul(s.n, o.d) == pmul(o.n, s.d)
    def conj(s):                 # f(D) -> f(1/D)
        if s.n == 0: return R(0)
        dn, dd = pdeg(s.n), pdeg(s.d)
        return R(pmul(prev(s.n), 1 << dd), pmul(prev(s.d), 1 << dn))
    def __repr__(s): return f"({sp.factor(polyD(s.n), modulus=2)})/({sp.factor(polyD(s.d), modulus=2)})"
Dsym = sp.Symbol('D')
def polyD(a): return sum(Dsym**i for i in range(a.bit_length()) if a >> i & 1) if a else 0
ONE, ZERO, D = R(1), R(0), R(0b10)
def Dp(k): return R(1 << k) if k >= 0 else R(1, 1 << -k)
def lp(*terms):                  # Laurent polynomial from exponent list
    return reduce(lambda a, b: a + b, [Dp(k) for k in terms], ZERO)
def mmul(A, B): return [[reduce(lambda x, y: x + y, [A[i][k] * B[k][j] for k in range(len(B))], ZERO) for j in range(len(B[0]))] for i in range(len(A))]
def dag(A): return [[A[j][i].conj() for j in range(len(A))] for i in range(len(A[0]))]
def det2(A): return A[0][0] * A[1][1] + A[0][1] * A[1][0]
def factors(r):                  # factor numerator over GF(2), return list of (poly-int, mult)
    f = sp.factor_list(polyD(r.n), Dsym, modulus=2)[1]
    out = []
    for fac, m in f:
        p = sp.Poly(fac, Dsym, modulus=2).all_coeffs()[::-1]
        out.append((sum((int(c) % 2) << i for i, c in enumerate(p)), m))
    return out
def selfrec(p): return prev(p) == p
def obstruction(detr):           # self-reciprocal irreducible P not in {D, D+1} with odd multiplicity
    return [(polyD(p), m) for p, m in factors(detr) if p not in (0b10, 0b11) and selfrec(p) and m % 2 == 1]
J = [[ZERO, ONE], [ONE, ZERO]]
# --- Corollary (b): binary even-rank obstruction
Om = [[lp(1, -1), ZERO], [ZERO, lp(1, -1, 2, -2)]]
print("Cor(b) det =", det2(Om), " obstruction:", obstruction(det2(Om)))
# --- Corollary (c): quaternary H=[1, 1+wD], built from scratch with GF(4) arithmetic.
# GF(4) elements as pairs (a,b) = a + b*w; w^2 = w + 1. Polynomials over GF(4) as dict exp->elem.
def g4mul(x, y):
    a, b = x; c, d = y   # (a+bw)(c+dw) = ac + (ad+bc)w + bd(w+1)
    return ((a*c + b*d) % 2, (a*d + b*c + b*d) % 2)
def g4conj(x): a, b = x; return ((a + b) % 2, b)          # w -> w^2 = w+1
def tr(x): a, b = x; return b                              # tr(a+bw) = b (tr(1)=0, tr(w)=1)
w = (0, 1); wb = (1, 1); one = (1, 0)
H = [{0: one}, {0: one, 1: w}]                              # [1, 1 + wD]
def scale(c, poly): return {e: g4mul(c, v) for e, v in poly.items()}
rows = [[scale(w, h) for h in H], [scale(wb, h) for h in H]]
def sympl(r1, r2):               # sum_k tr( r1_k(D) * conj(r2_k(1/D)) ) as Laurent poly over GF(2)
    acc = {}
    for p, q in zip(r1, r2):
        for e1, v1 in p.items():
            for e2, v2 in q.items():
                c = tr(g4mul(v1, g4conj(v2)))
                if c: acc[e1 - e2] = acc.get(e1 - e2, 0) ^ 1
    return lp(*[e for e, v in acc.items() if v])
OmQ = [[sympl(rows[i], rows[j]) for j in range(2)] for i in range(2)]
print("Cor(c) Omega_Q == paper:", OmQ[0][0] == lp(1, -1) and OmQ[0][1] == lp(0, -1) and OmQ[1][0] == lp(0, 1) and OmQ[1][1] == lp(1, -1))
print("        det =", det2(OmQ), " obstruction:", obstruction(det2(OmQ)))
# --- l-expansion by the block formula [Om_l]_{a,b} = floor(D^{(a-b)/l} Om(D^{1/l})), Om given by exponent dict
def expand(Om_terms, l):         # Om_terms: r x r list of lists of exponents (Laurent polys over GF(2))
    r = len(Om_terms)
    M = [[ZERO] * (l * r) for _ in range(l * r)]
    for a in range(l):
        for b in range(l):
            for i in range(r):
                for j in range(r):
                    ex = [(k + a - b) // l for k in Om_terms[i][j] if (k + a - b) % l == 0]
                    M[a * r + i][b * r + j] = lp(*ex)
    return M
def detM(M):                     # Gaussian elimination over GF(2)(D)
    M = [row[:] for row in M]; n = len(M); d = ONE
    for c in range(n):
        p = next((r for r in range(c, n) if not (M[r][c] == ZERO)), None)
        if p is None: return ZERO
        if p != c: M[c], M[p] = M[p], M[c]
        d = d * M[c][c]; iv = M[c][c].inv()
        for r in range(c + 1, n):
            if not (M[r][c] == ZERO):
                f = M[r][c] * iv
                M[r] = [M[r][k] + f * M[c][k] for k in range(n)]
    return d
OmQ_terms = [[[1, -1], [0, -1]], [[0, 1], [1, -1]]]
for l in [1, 2, 3]:
    dl = detM(expand(OmQ_terms, l))
    print(f"quaternary l={l}: det(Om_l) obstruction primes:", obstruction(dl))
# --- Prop wb-sec7: explicit R_WB
OmWB = [[lp(1, -1), lp(-1)], [lp(1), lp(1, -1)]]
P3 = R(0b111)  # D^2+D+1
RWB = [[D, ONE], [R(pmul(0b100, 0b11)) / (P3 * P3), R(0b1000) / (P3 * P3)]]
print("R_WB * Om_WB * R_WB^dag == J:", mmul(mmul(RWB, OmWB), dag(RWB)) == J)
# --- Thm period (b): g=[1|D^3+D^4], Om_2 and explicit R_14
Om14 = [[[4, 3, -3, -4]]]
Om2 = expand(Om14, 2)
print("Om_2 entries == paper:", Om2[0][0] == lp(2, -2) and Om2[0][1] == lp(1, -2) and Om2[1][0] == lp(2, -1) and Om2[1][1] == lp(2, -2))
P7 = R(0b1111111)
R14 = [[R(1, 0b11), ONE], [R(0b10100) / P7, R(0b10000) / P7]]
print("R_14 * Om_2 * R_14^dag == J:", mmul(mmul(R14, Om2), dag(R14)) == J)
# --- Thm period (a): g=[1|D+D^3]: Om = D^-3 (D+1)^6 ; l=2 obstruction-free and rank parity even
Om8 = [[[1, -1, 3, -3]]]
print("period-8 code: Om =", lp(1, -1, 3, -3), "| l=2 obstruction:", obstruction(detM(expand(Om8, 2))))
# --- Thm period (c): Q33 collision code
P1 = sum(1 << e for e in [10, 7, 5, 3, 0]); P2 = sum(1 << e for e in [10, 9, 5, 1, 0])
print("P1,P2 irreducible & self-reciprocal:", [ (len(sp.factor_list(polyD(p), Dsym, modulus=2)[1]) == 1, selfrec(p)) for p in (P1, P2)])
print("P1*P2 divides D^33+1:", pdivmod((1 << 33) | 1, pmul(P1, P2))[1] == 0)
Q33 = pmul(0b101, pmul(P1, P2)); print("deg Q33 =", pdeg(Q33), " coeff D^11 =", Q33 >> 11 & 1, " self-rec:", selfrec(Q33))
terms = [e - 11 for e in range(pdeg(Q33) + 1) if Q33 >> e & 1]
for l in [1, 2, 3, 4, 6]:
    dl = detM(expand([[terms]], l))
    print(f"Q33 l={l}: rank parity l*rho={l} -> {'even' if l % 2 == 0 else 'odd'}; obstruction primes:", obstruction(dl))
