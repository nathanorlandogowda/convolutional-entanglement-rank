# Effective Tsen-Lang (Remark rem:lang-effective): for a1,a2,a3 in F2[t], deg <= e, the 6-variable form
# q = sum a_i (u_i^2 + t u_i v_i + v_i^2) has a nonzero zero with deg u_i, v_i <= e (Chevalley-Warning count).
# Search (meet in the middle) in F2[t] coordinates; verify each hit independently in K = F2(D), t = D + 1/D.
# Run: python -I lang_search.py
import random, warnings; warnings.filterwarnings("ignore")
import os; TOOL = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cc_check.py")
exec(open(TOOL).read().split("# --- Corollary (b)")[0])        # GF(2)(D) toolkit: R, pmul, pdeg, lp, ...
def tsq(a): return pmul(a, a)
def norm_t(u, v): return tsq(u) ^ pmul(0b10, pmul(u, v)) ^ tsq(v)  # u^2 + t u v + v^2 in F2[t]
def search(a, smax):
    for s in range(smax + 1):
        box = [(u, v) for u in range(1 << (s + 1)) for v in range(1 << (s + 1))]
        V = [[pmul(ai, norm_t(u, v)) for (u, v) in box] for ai in a]
        d3 = {}
        for k, val in enumerate(V[2]): d3.setdefault(val, k)
        for i, v1 in enumerate(V[0]):
            for j, v2 in enumerate(V[1]):
                if i == 0 and j == 0: continue
                k = d3.get(v1 ^ v2)
                if k is not None: return s, (box[i], box[j], box[k])
    return None, None
T = D + D.inv()                                                  # t = D + 1/D in K
def t_to_K(p):                                                   # p(t) -> element of K (Horner)
    acc = ZERO
    for k in range(pdeg(p), -1, -1) if p else []: acc = acc * T + (ONE if p >> k & 1 else ZERO)
    return acc
def verify_in_K(a, sol):
    tot = ZERO
    for ai, (u, v) in zip(a, sol):
        x = t_to_K(u) + t_to_K(v) * D
        tot = tot + t_to_K(ai) * x * x.conj()
    nonzero = any(u or v for (u, v) in sol)
    return tot == ZERO and nonzero
random.seed(2026)
cases = [((1, 1 ^ 0b10, 1 ^ 0b10), "a=(1,1+t,1+t)"), ((1, 0b11, 0b111), "a=(1,1+t,1+t+t^2)")]
for e in (1, 2, 3, 4):
    for _ in range(6):
        cases.append((tuple(random.randrange(1 << e, 1 << (e + 1)) if random.random() < .7 else random.randrange(1, 1 << (e + 1)) for _ in range(3)), None))
worst = 0
for a, name in cases:
    e = max(pdeg(x) for x in a)
    s, sol = search(a, e)
    ok = sol is not None and verify_in_K(a, sol)
    worst = max(worst, -1 if s is None else s - e)
    print(f"{name or 'a=' + str([bin(x) for x in a])}: e={e} found at degree s={s} <= e: {s is not None and s <= e}; "
          f"x=(u_i,v_i)={[(bin(u), bin(v)) for u, v in sol] if sol else None}; h(x,x)=0 in K: {ok}")
print("ALL FOUND WITHIN LANG BOUND (s <= e) AND VERIFIED IN K:", worst <= 0)
