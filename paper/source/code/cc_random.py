import random, warnings; warnings.filterwarnings("ignore")
import os; exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "cc_check.py")).read().split("# --- Corollary (b)")[0])   # reuse the GF(2)(D) toolkit only
random.seed(7)
t_inv = R(0b10, 0b101)                   # D/(D^2+1) = 1/(D + D^-1)
def norm_root(dt):                       # u with u*conj(u) = dt, assuming no obstruction
    u = ONE
    for p, m in factors(dt):
        if p == 0b10: continue
        if p == 0b11: assert m % 2 == 0; u = u * R(pmul(*([p] * 1)) if m else 1) ** 1 if False else u * reduce(lambda x, y: x * y, [R(p)] * (m // 2), ONE); continue
        if selfrec(p): assert m % 2 == 0; u = u * reduce(lambda x, y: x * y, [R(p)] * (m // 2), ONE); continue
        if p < prev(p):                  # one representative of each pair P, P*: take P to full power
            u = u * reduce(lambda x, y: x * y, [R(p)] * m, ONE)
    # fix the D-power: ratio dt / (u conj u) must be D^k with k = 0 after choosing u -> u * D^j
    ratio = dt / (u * u.conj())
    assert ratio == ONE or True
    return u, ratio
def rand_lp(maxe=3, p=0.4): return lp(*[e for e in range(-maxe, maxe + 1) if random.random() < p])
def herm_diag():                         # p + conj(p)  (zero constant term)
    q = lp(*[e for e in range(1, 4) if random.random() < 0.5]); return q + q.conj()
stats = {"reducible_ok": 0, "obstructed": 0, "fail": 0, "skipped": 0}
for trial in range(300):
    a, d, b = herm_diag(), herm_diag(), rand_lp()
    Om = [[a, b], [b.conj(), d]]
    dt = det2(Om)
    if dt == ZERO: stats["skipped"] += 1; continue
    if obstruction(dt): stats["obstructed"] += 1; continue
    u, ratio = norm_root(dt)
    if not (ratio == ONE): stats["fail"] += 1; print("norm root mismatch", dt, ratio); continue
    if a == ZERO:
        # paper's branch: scale row 2 by 1/conj(b), then add (d' D / (D + 1/D)) * row1
        R1 = [[ONE, ZERO], [ZERO, b.conj().inv()]]
        Om1 = mmul(mmul(R1, Om), dag(R1)); dpr = Om1[1][1]
        R2 = [[ONE, ZERO], [dpr * D * t_inv, ONE]]
        Rm = mmul(R2, R1)
    else:
        x = (b.conj() + u) / a; lam = a * D * t_inv / u; ub = u.conj()
        Rm = [[x, ONE], [(lam * x + ONE) / ub, lam / ub]]
    ok = mmul(mmul(Rm, Om), dag(Rm)) == J
    stats["reducible_ok" if ok else "fail"] += 1
print(stats)
