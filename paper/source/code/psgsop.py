# Wilde-Brun's polynomial symplectic Gram-Schmidt orthogonalization procedure (PSGSOP), implemented from the text of
# arXiv:0807.3803 (QIP 9 (2010) 509), Sec. 5.2.2, steps 1-4, acting on the shifted symplectic product matrix.
# Reading used: at each l the ORIGINAL check matrix is l-expanded (Lemma 1 / eq. (7)) and steps 1-3 are run;
# if they stall (step 4) we set l := l + 1 and start again.  Pivot rule: first index (step 1: least i;
# steps 2-3: least pair (i, j), i < j, in lexicographic order); priority step 1 > step 2 > step 3, as in the text
# ("repeat the previous step or this step ... If not, see if the conditions for step three hold").
# Also: Omega_WB derived from Wilde-Brun's Sec. 7 generators, and WB's printed Omega_2 compared with eq. (7).
# Run:  python -I psgsop.py      (exact GF(2)(D) arithmetic from cc_check.py)
import os, sys, random, warnings; warnings.filterwarnings("ignore")
HERE = os.path.dirname(os.path.abspath(__file__))
exec(open(os.path.join(HERE, "cc_check.py")).read().split("# --- Corollary (b)")[0])
cc = open(os.path.join(HERE, "cc_check.py")).read()
exec("def expand(Om_terms, l):" + cc.split("def expand(Om_terms, l):")[1].split("OmQ_terms =")[0])

def is_mono(x):                      # x = D^m for some integer m (a unit of F2[D, 1/D])
    return x.n != 0 and x.n & (x.n - 1) == 0 and x.d & (x.d - 1) == 0

def psgsop_once(Om, pivot="first", rng=None):
    """Steps 1-3 on a Hermitian Gram matrix Om (list of lists of R). Returns (success, n_ebits, n_ancillas)."""
    idx = list(range(len(Om))); M = {(i, j): Om[i][j] for i in idx for j in idx}
    ebits = anc = 0
    while idx:
        order = idx[:] if pivot == "first" else rng.sample(idx, len(idx))
        # step 1: a generator orthogonal to everything
        s1 = next((i for i in order if all(M[i, j] == ZERO for j in idx)), None)
        if s1 is not None:
            idx.remove(s1); anc += 1; continue
        zd = [i for i in order if M[i, i] == ZERO]
        pairs = [(i, j) for a, i in enumerate(zd) for j in zd[a + 1:] if not (M[i, j] == ZERO)]
        pr = next(((i, j) for i, j in pairs if is_mono(M[i, j])), None)       # step 2
        if pr is None and pairs: pr = pairs[0]                               # step 3
        if pr is None: return False, ebits, anc                              # step 4
        p, q = pr
        c = M[q, p].inv()                    # h_q := h_q / (h_q . h_p)  ->  h_p . h_q = 1
        for j in idx: M[q, j] = c * M[q, j]
        for j in idx: M[j, q] = M[q, j].conj()
        assert M[p, q] == ONE and M[q, p] == ONE and M[q, q] == ZERO
        rest = [i for i in idx if i not in (p, q)]
        a = {i: M[i, q] for i in rest}; b = {i: M[i, p] for i in rest}       # h_i' = h_i + a_i h_p + b_i h_q
        new = {}
        for i in rest:
            for j in rest:
                if j < i: continue
                v = M[i, j] + a[i] * b[j].conj() + b[i] * a[j].conj()
                new[i, j] = v; new[j, i] = v.conj() if i != j else v
        for k, v in new.items(): M[k] = v
        idx = rest; ebits += 1
    return True, ebits, anc

def psgsop(terms, lmax, pivot="first", rng=None):
    for l in range(1, lmax + 1):
        ok, e, a = psgsop_once(expand(terms, l), pivot, rng)
        if ok: return l, e, a
    return None, None, None

# ---- Omega_WB from Wilde-Brun's Sec. 7 generators -------------------------------------------------------------
# (i) the polynomial check matrix printed after their eq. (23):  [Z | X] = [1+D D 1 D ; 0 1 0 0 | 0 1 0 0 ; 1+D 1+D 1 D]
Zwb = [[lp(0, 1), lp(1), lp(0), lp(1)], [ZERO, ONE, ZERO, ZERO]]
Xwb = [[ZERO, ONE, ZERO, ZERO], [lp(0, 1), lp(0, 1), lp(0), lp(1)]]
add = lambda A, B: [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]
OmWB_gen = add(mmul(Zwb, dag(Xwb)), mmul(Xwb, dag(Zwb)))
OmWB = [[lp(1, -1), lp(-1)], [lp(1), lp(1, -1)]]
print("Omega_WB from WB's polynomial check matrix == paper:", OmWB_gen == OmWB)
# (ii) from the classical GF(4) generator of their eq. (18), h = [1+D, wbar+D, 1, D], rows wbar*h and w*h, map (22)
exec("def g4mul(x, y):" + cc.split("def g4mul(x, y):")[1].split("w = (0, 1)")[0])   # GF(4) mult, conj, trace
def scale(c, poly): return {e: g4mul(c, v) for e, v in poly.items()}
exec("def sympl(r1, r2):" + cc.split("def sympl(r1, r2):")[1].split("OmQ = ")[0])
hq = [{0: (1, 0), 1: (1, 0)}, {0: (1, 1), 1: (1, 0)}, {0: (1, 0)}, {1: (1, 0)}]
rowsWB = [[scale((1, 1), x) for x in hq], [scale((0, 1), x) for x in hq]]   # wbar*h first, as in their (23)
OmWB_18 = [[sympl(rowsWB[i], rowsWB[j]) for j in range(2)] for i in range(2)]
print("Omega_WB from WB eq. (18) via the GF(4) import == paper:", OmWB_18 == OmWB)
WB_terms = [[[1, -1], [-1]], [[1], [1, -1]]]
Om2 = expand(WB_terms, 2)
printed = [[ZERO, ZERO, lp(0, -1), lp(-1)], [ZERO, ZERO, lp(0), lp(0, -1)],
           [lp(0, 1), lp(0), ZERO, ZERO], [lp(1), lp(0, 1), ZERO, ZERO]]
print("eq. (7) reproduces WB's printed Omega_2 for the Sec. 7 code:", Om2 == printed)
# no Laurent-polynomial (unimodular) R can reduce Omega_WB at l = 1: det Omega_WB = D^-2 P3^2 is not a unit
print("det Omega_WB =", det2(OmWB), "| is a unit of F2[D,1/D]:", is_mono(det2(OmWB)))

# Prop. (greedy PSGSOP)(2): H = [I_3 | X] gives Omega = X + X^dag; decoupling on (h1, h2) makes h3' . h3' = D + 1/D
Xg = [[ZERO, ONE, ONE], [ZERO, ZERO, ZERO], [ZERO, D, ZERO]]
Omg = add(Xg, dag(Xg))
print("Prop greedy(2): Omega == [[0,1,1],[1,0,1/D],[1,D,0]]:", Omg == [[ZERO, ONE, ONE], [ONE, ZERO, lp(-1)], [ONE, D, ZERO]])
a3, b3 = Omg[2][1], Omg[2][0]
print("   h3'.h3' = h33 + Tr(a3 conj b3) == D + 1/D:", Omg[2][2] + a3 * b3.conj() + b3 * a3.conj() == lp(1, -1))
# hand proof in Thm (period)(c): P1 P2 = (D^22 + D^11 + 1)/(D^2 + D + 1) = Phi_33
P1_ = sum(1 << e for e in [10, 7, 5, 3, 0]); P2_ = sum(1 << e for e in [10, 9, 5, 1, 0])
q_, r_ = pdivmod((1 << 22) | (1 << 11) | 1, 0b111)
print("P1*P2 == (D^22+D^11+1)/(D^2+D+1):", r_ == 0 and q_ == pmul(P1_, P2_))
# ---- PSGSOP on the examples ---------------------------------------------------------------------------------
P1 = sum(1 << e for e in [10, 7, 5, 3, 0]); P2 = sum(1 << e for e in [10, 9, 5, 1, 0]); Q33 = pmul(0b101, pmul(P1, P2))
cases = [("WB Sec. 7", WB_terms, 1, 6),
         ("quaternary [1,1+wD]", [[[1, -1], [0, -1]], [[0, 1], [1, -1]]], 3, 6),
         ("period-8  [1|D+D^3]", [[[1, -1, 3, -3]]], 2, 8),
         ("period-14 [1|D^3+D^4]", [[[4, 3, -3, -4]]], 2, 14),
         ("period-66 Q33 code", [[[e - 11 for e in range(pdeg(Q33) + 1) if Q33 >> e & 1]]], 6, 66),
         ("period-2  [1|D]", [[[1, -1]]], 2, 2),
         ("period-6  [1|D+D^2]", [[[1, -1, 2, -2]]], 6, 6)]
res = {}
for name, terms, lmin_, per in cases:
    l, e, a = psgsop(terms, lmax=per + 2)
    res[name] = l
    print(f"PSGRESULT {name.split()[0]}-{per} {l}")
    print(f"PSGSOP (first-index pivots) on {name}: reaches standard form at l = {l} "
          f"({e} ebits, {a} ancillas)   [l_min = {lmin_}, period = {per}]")
# randomized pivot orders: smallest l at which some tried pivot sequence succeeds (an upper bound on what
# PSGSOP with the best pivot rule reaches; 30 random orders per l)
rng = random.Random(11); NPIV = 30; print("PSGNPIV", NPIV)
for name, terms, lmin_, per in cases:
    best = None
    for l in range(1, per + 1):
        if any(psgsop_once(expand(terms, l), "random", rng)[0] for _ in range(NPIV)): best = l; break
    print(f"PSGRANDOM {name.split()[0]}-{per} {best}")
    print(f"PSGSOP, 30 random pivot orders per l, on {name}: first success at l = {best}")
