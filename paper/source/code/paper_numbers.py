# Emits ../numbers.tex: every number the paper quotes from a computation, recomputed here (exact GF(2)(D)
# arithmetic from cc_check.py) or parsed from the outputs of the other check scripts, which must all pass.
# Run from anywhere:  python -I paper_numbers.py
import os, re, sys, subprocess, warnings; warnings.filterwarnings("ignore")
from math import gcd
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)  # release copy: numbers_tex.py sits next to this file
from numbers_tex import Numbers
exec(open(os.path.join(HERE, "cc_check.py")).read().split("# --- Corollary (b)")[0])
N = Numbers(os.path.join(os.path.dirname(HERE), "numbers.tex"))

def order(f):                       # least e >= 1 with f | D^e + 1 (f(0) = 1)
    assert f & 1
    e = 1
    while pdivmod((1 << e) | 1, f)[1]: e += 1
    return e
def num_poly(r):                    # D^k * r as a polynomial with r(0) != 0: strip D-powers of num and den
    assert r.d == 1 or r.d & (r.d - 1) == 0, "denominator must be a power of D"
    n = r.n
    while not n & 1: n >>= 1
    return n
def lmin(terms, rho, lmax=80):      # least l with l*rho even and no odd self-reciprocal factor in det(Om_l)
    for l in range(1, lmax + 1):
        if (l * rho) % 2 == 0 and not obstruction(detM(expand(terms, l))): return l
cc = open(os.path.join(HERE, "cc_check.py")).read()
exec("def expand(Om_terms, l):" + cc.split("def expand(Om_terms, l):")[1].split("OmQ_terms =")[0])
from math import lcm

rows = {                            # name: (Laurent exponent matrix of Omega, rank)
    "A": ([[[1, -1]]], 1),                       # g = [1 | D]
    "B": ([[[1, -1, 2, -2]]], 1),                # g = [1 | D + D^2]
    "C": ([[[1, -1, 3, -3]]], 1),                # g = [1 | D + D^3]  (Omega = t^3)
    "E": ([[[4, 3, -3, -4]]], 1),                # g = [1 | D^3 + D^4]
    "W": ([[[1, -1], [-1]], [[1], [1, -1]]], 2), # Wilde-Brun Sec. 7
    "Q": ([[[1, -1], [0, -1]], [[0, 1], [1, -1]]], 2),  # quaternary H = [1, 1 + w D]
}
P1 = sum(1 << e for e in [10, 7, 5, 3, 0]); P2 = sum(1 << e for e in [10, 9, 5, 1, 0])
Q33 = pmul(0b101, pmul(P1, P2))
rows["X"] = ([[[e - 11 for e in range(pdeg(Q33) + 1) if Q33 >> e & 1]]], 1)
# the generator g = [1 | p(D)] behind the Q33 code: p + p(1/D) = D^-11 Q33
p = lp(1, 3, 4, 6, 7, 9, 10, 11)
assert (p + p.conj()) * Dp(11) == R(Q33), "p(D) + p(1/D) != D^-11 Q33"
assert pdeg(Q33) == 22 and not (Q33 >> 11 & 1)

def det_of(terms):
    return detM(expand(terms, 1))
names = {"A": "One", "B": "Two", "C": "Three", "E": "Four", "W": "WB", "Q": "Quat", "X": "Coll"}
for k, (terms, rho) in rows.items():
    dt = det_of(terms)
    per = order(num_poly(dt))
    ords = [order(pp) for pp, m in factors(dt) if pp not in (0b10, 0b11) and selfrec(pp) and m % 2 == 1]
    llcm = lcm(*(([2] if rho % 2 else []) + ords)) if (rho % 2 or ords) else 1
    lm = lmin(terms, rho)
    N.add("Per" + names[k], per); N.add("Llcm" + names[k], llcm); N.add("Lmin" + names[k], lm)
    print(f"{k}: rho={rho} per={per} l_lcm={llcm} l_min={lm} S={obstruction(dt)}")

# Table 1 of the paper (Sec. 1): g = [1 | D + D^3] (one qubit, one generator per frame) at l = l_min and l = period
from fractions import Fraction
tC, rhoC = rows["C"]; perC = order(num_poly(det_of(tC))); lmC = lmin(tC, rhoC)
for nm, l in (("Min", lmC), ("Per", perC)):
    dl = detM(expand(tC, l))
    assert dl.n != 0 and not obstruction(dl) and (l * rhoC) % 2 == 0, l   # Omega_l nondegenerate, l admissible
    N.add("ExQubits" + nm, 1 * l); N.add("ExEbits" + nm, l * rhoC // 2)
N.add("ExRate", Fraction(rhoC, 2))

# order of 2 modulo 33 and the degree of the collision polynomial
o = next(k for k in range(1, 40) if pow(2, k, 33) == 1); N.add("OrdThirtyThree", o)
N.add("DegQ", pdeg(Q33))
# Lemma two-adic: all odd m <= MAXM that are periods of self-reciprocal irreducibles, every divisor m' > 1
MAXM = 255; periods = [m for m in range(3, MAXM + 1, 2) if any(pow(2, k, m) == m - 1 for k in range(1, m))]
pairs = 0
for m in periods:
    om = next(k for k in range(1, m + 1) if pow(2, k, m) == 1)
    for mp in [d for d in range(3, m + 1) if m % d == 0]:
        omp = next(k for k in range(1, mp + 1) if pow(2, k, mp) == 1)
        assert om % omp == 0 and (om // omp) % 2 == 1, (m, mp); pairs += 1
N.add("NSelfRecPeriods", len(periods)); N.add("MaxPeriodChecked", MAXM); N.add("NPeriodPairs", pairs)

def run(script):
    out = subprocess.run([sys.executable, "-I", os.path.join(HERE, script)], capture_output=True, text=True, cwd=HERE)
    assert out.returncode == 0, out.stderr[-2000:]
    return out.stdout
o = run("cc_check.py"); assert o.count(": True") >= 4 and "l=3: det(Om_l) obstruction primes: []" in o
o = run("cc_random.py"); st = eval(re.search(r"\{.*\}", o).group(0)); assert st["fail"] == 0
N.add("NRandTwo", sum(st.values())); N.add("NRandTwoOk", st["reducible_ok"]); N.add("NRandTwoObs", st["obstructed"])
N.add("NRandTwoSing", st["skipped"])
o = run("lang_search.py"); assert "ALL FOUND WITHIN LANG BOUND (s <= e) AND VERIFIED IN K: True" in o
es = [int(x) for x in re.findall(r"e=(\d+) found", o)]; N.add("NLang", len(es)); N.add("LangMaxE", max(es))
o = run("thm23_check.py")
m = re.search(r"random F4\[D\] tests: (\d+) codes.*failures = 0", o); N.add("NRandQuat", int(m.group(1)))
m = re.search(r"Thm 3: (\d+) random codes, L from 2m\+1 to 2m\+(\d+): max\|rank_open - L rho\| = (\d+), max\|rank_per - L rho\| = (\d+)", o)
N.add("NRandToep", int(m.group(1))); N.add("LSpan", int(m.group(2))); N.add("MaxDevOpen", int(m.group(3))); N.add("MaxDevPer", int(m.group(4)))
o = run("psgsop.py")
assert o.count(": True") == 6, o
res = re.findall(r"PSGRESULT \S+ (\d+)", o); rnd = re.findall(r"PSGRANDOM \S+ (\d+)", o)
for nm, v, w in zip(["WB", "Quat", "Three", "Four", "Coll", "One", "Two"], res, rnd):
    N.add("Psg" + nm, int(v)); assert v == w, (nm, v, w)       # random pivot orders reach the same l
N.add("NPivotOrders", int(re.search(r"PSGNPIV (\d+)", o).group(1)))
N.write(); print(open(N.path).read())
