import random, math, time
from fractions import Fraction
from math import comb
exec(open('lemma1.py').read().split("for S in (40, 80):")[0])

S = 40; s = S; W = 2**s; p = s            # power-of-two width, exact t  (eps_t = 0)

def ghat_k(c, T, p, k):
    """D6: k guard bits. internal scale 2^k, ceil at every level, final ceil back to integer ulps."""
    one = 1 << p
    w = [ci << k for ci in c]
    for _ in range(n):
        w = [w[i] + (-((-T*(w[i+1]-w[i])) // one)) for i in range(len(w)-1)]
    return -((-w[0]) >> k)                 # ceil(w / 2^k)

def mM(c, width):
    d = [Fraction(n*(c[i+1]-c[i]), width) for i in range(n)]
    return float(min(-x for x in d)), float(max(-x for x in d))

cA = build_curve(S)
curves = {"A (slope~0.44..4)": (cA, [0, 2, 4, 5, 8, 12]),
          "B (slope/32)":      ([round(ci/32) for ci in cA], [0, 4, 8, 9, 10, 12]),
          "C (slope/4096)":    ([round(ci/4096) for ci in cA], [0, 8, 16, 17, 20])}

random.seed(2026)
t0 = time.time()
for name, (c, ks) in curves.items():
    m, M = mM(c, W)
    print("\n=== curve %s : m=%.3e  M=%.3e ===" % (name, m, M))
    pts_e = [random.randrange(0, W+1) for _ in range(3000)] + list(range(0, 300)) + list(range(W-300, W+1))
    pts_adj = [random.randrange(0, W) for _ in range(25000)] + list(range(0, 3000)) + list(range(W-3000, W))
    for k in ks:
        eta = n*(1-2.0**-p) * 2.0**-k
        E = 1 + eta
        # --- evaluation error, exact rational reference
        emin, emax, esum = 1e9, 0.0, 0.0
        for T in pts_e:
            e = float(ghat_k(c, T, p, k) - exact_g(c, T, s))
            emin = min(emin, e); emax = max(emax, e); esum += e
        # --- adjacent monotonicity scan
        up = tie = 0
        for T in pts_adj:
            a, b = ghat_k(c, T, p, k), ghat_k(c, T+1, p, k)
            if b > a: up += 1
            elif b == a: tie += 1
        # --- theorem (i) at scale >= E/m (two-sided)
        D = math.ceil(E/m) if E/m < 10**7 else 10**7
        viol = 0; tested = 0
        for _ in range(3000):
            if D >= W-2: break
            T1 = random.randrange(0, W-D-1); T2 = T1 + D + random.randrange(0, 10**6)
            if T2 > W: continue
            diff = ghat_k(c, T1, p, k) - ghat_k(c, T2, p, k); dx = T2-T1; tested += 1
            if not (diff > 0 and m*dx - E - 1e-9 <= diff <= M*dx + E + 1e-9): viol += 1
        guar = "YES" if eta < m else "no "
        print("k=%2d | e in [%.3f, %.3f] (bound <%.4f) mean %.3f | eta<m guaranteed: %s | adjacent: strict increases %5d, ties %5d / %d | (i) at dx>=%d: %d/%d violations"
              % (k, emin, emax, E, esum/len(pts_e), guar, up, tie, len(pts_adj), D, viol, tested))
        assert emin >= 0 and emax < E + 1e-9, "Lemma 1 (D6) violated"
        if eta < m: assert up == 0, "Lemma 1' violated: ghat increased although eta<m"
print("\nelapsed %.0fs" % (time.time()-t0))
