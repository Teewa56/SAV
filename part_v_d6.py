import random, math
from fractions import Fraction
from math import comb
exec(open('lemma1.py').read().split("for S in (40, 80):")[0])

K = 8
S = 40; s = S; W = 2**s
c = build_curve(S)
d = [Fraction(n*(c[i+1]-c[i]), W) for i in range(n)]
m = float(min(-x for x in d)); M = float(max(-x for x in d)); E = 1 + n*2.0**-K
print("m=%.5f M=%.5f E=%g  E/m=%.3f" % (m, M, E, E/m))

def ghat_k(c, T, p, k):
    one = 1 << p
    w = [ci << k for ci in c]
    for _ in range(n):
        w = [w[i] + (-((-T*(w[i+1]-w[i])) // one)) for i in range(len(w)-1)]
    return -((-w[0]) >> k)
K = 8
G  = lambda T: ghat_k(c, T, s, K)
def Gx(T):                              # exact real curve (T may be Fraction)
    T = Fraction(T)
    return sum(c[i]*comb(n,i)*T**i*(W-T)**(n-i) for i in range(n+1)) / Fraction(W)**n

def bisect_pred(P, lo, hi):
    """invariant P(lo)=True, P(hi)=False  ->  returns lo with P(lo), not P(lo+1). iterations = ceil(log2(hi-lo))"""
    it = 0
    while hi - lo > 1:
        mid = (lo+hi)//2
        if P(mid): lo = mid
        else: hi = mid
        it += 1
    return lo, it

# ---------- Y-in swap (X out): pool x -> x-k, y -> y+dy ----------
def y_in(T, dy):
    thr = G(T) + dy
    P = lambda k: G(T-k) <= thr          # slack-feasibility of k
    if P(T): return T, 0                  # clamp at domain edge
    return bisect_pred(P, 0, T)           # P(0) is true (dy>=0)

random.seed(5)
worst_hi = -1e9; worst_lo = 1e9; rho_hi = -1e18; rho_lo = 1e18; iters = 0; N = 0; clamped = 0
for _ in range(3000):
    T = random.randrange(2**20, W)
    ymax = G(0) - G(T)
    dy = max(1, int(ymax * 10**(-random.uniform(0, 12))))
    k, it = y_in(T, dy)
    if k == T: clamped += 1; continue
    # ideal real k*: g(T-k*) = g(T) + dy   (g decreasing in T-k)
    lo, hi = Fraction(0), Fraction(T)
    target = Gx(T) + dy
    for _ in range(80):
        mid = (lo+hi)/2
        if Gx(T-mid) <= target: lo = mid
        else: hi = mid
    kstar = float(lo)
    rho = float(Gx(T-k) - Gx(T) - dy)
    worst_hi = max(worst_hi, k - kstar); worst_lo = min(worst_lo, k - kstar)
    rho_hi = max(rho_hi, rho); rho_lo = min(rho_lo, rho); iters = max(iters, it); N += 1
print("\n(v) Y-in, locally-maximal k (bisection), %d trials (%d clamped, skipped)" % (N, clamped))
print("  k - k*   in [%.3f, %.3f]   claim: (-E/m-1, +E/m] = (%.2f, %.2f]" % (worst_lo, worst_hi, -E/m-1, E/m))
print("  rho (Y-space) in [%.3f, %.3f]   claim: (-E-M, E] = (%.2f, %.2f]" % (rho_lo, rho_hi, -E-M, E))
print("  max bisection iterations: %d  (cap = ceil(log2(2^40)) = 40)" % iters)

# ---------- X-in exact-out of Y: pool x -> x+dx, y -> y-dy ----------
def x_in_exact_out(T, dy):
    thr = G(T) - dy
    P = lambda dx: G(T+dx) <= thr
    if not P(W-T): return None            # not enough liquidity -> revert
    return bisect_pred(P, 0, W-T)[0] + 1  # smallest feasible dx = (lo+1), since P(lo) false, P(lo+1) true  (see note)
# note: bisect_pred assumes P(lo)=True; for the dual predicate invert it
def x_in_exact_out(T, dy):
    thr = G(T) - dy
    Q = lambda dx: not (G(T+dx) <= thr)   # Q true = infeasible (trader underpays)
    if Q(W-T): return None
    lo, _ = bisect_pred(Q, 0, W-T)        # Q(lo) true, Q(lo+1) false -> dx = lo+1 feasible, dx-1 infeasible
    return lo+1

mx = -1e9; mn = 1e9; r_hi=-1e18; r_lo=1e18; N=0
for _ in range(3000):
    T = random.randrange(0, W//2)
    dymax = G(T) - G(W)
    dy = max(1, int(dymax * 10**(-random.uniform(0, 12))))
    dx = x_in_exact_out(T, dy)
    if dx is None: continue
    lo, hi = Fraction(0), Fraction(W-T)
    target = Gx(T) - dy
    for _ in range(80):
        mid = (lo+hi)/2
        if Gx(T+mid) > target: lo = mid
        else: hi = mid
    dxs = float(hi)
    mx = max(mx, dx-dxs); mn = min(mn, dx-dxs)
    rho = float(Gx(T+dx) - Gx(T) + dy)         # negative => trader paid more than ideal
    r_hi = max(r_hi, rho); r_lo = min(r_lo, rho); N += 1
print("\n(v') X-in exact-out, locally-minimal dx, %d trials" % N)
print("  dx - dx* in [%.3f, %.3f]   claim: [-E/m, +E/m+1) = [%.2f, %.2f)" % (mn, mx, -E/m, E/m+1))
print("  rho in [%.3f, %.3f]   claim: [-E-M, E)" % (r_lo, r_hi))

# ---------- THE max(0,.) question in the exact-in rule ----------
print("\n--- exact-in rule: can g^(x+dx) > g^(x) happen (so that max(0,.) would pay 0 and break slack)? ---")
random.seed(9)
found = []
scan = list(range(0, 300000)) + list(range(W-300000, W-1)) + [random.randrange(0, W-3) for _ in range(300000)]
for T in scan:
    if G(T+1) > G(T):
        found.append(T)
        if len(found) >= 3: break
print("scanned %d adjacent pairs; strict increases found: %d %s" % (len(scan), len(found), found))
# also larger steps in the dust zone
found2 = []
for _ in range(200000):
    T = random.randrange(0, W-40); dx = random.randrange(2, 40)
    if G(T+dx) > G(T): found2.append((T,dx)); break
print("random dx in [2,40): strict increases found: %d %s" % (len(found2), found2))

# ---------- random-walk simulation of the FIXED rule: sigma never decreases, cycles never profit ----------
def swap_exact_in(T, y, dx):
    if T+dx > W: return None
    out = G(T) - G(T+dx)
    if out < 0: return None                  # FIX: revert instead of max(0,.)
    return T+dx, y-out
random.seed(21)
bad = 0; steps = 0
for trial in range(300):
    T = W//2; y = G(T) + random.randrange(0, 50)      # small initial slack
    T0, y0 = T, y; sig0 = y - G(T)
    for _ in range(60):
        r = random.random()
        mag = int(2**random.uniform(0, 36))
        if r < 0.4:
            res = swap_exact_in(T, y, mag)
            if res: T, y = res; 
        elif r < 0.8:
            dy = max(1, int(mag*random.uniform(0.3,3)))
            if T >= 1:
                k, _ = y_in(T, dy)
                if k > 0 and T-k >= 0: T, y = T-k, y+dy
        else:
            dy = max(1, int(mag*random.uniform(0.3,3)))
            if y - dy > 0:
                dx = x_in_exact_out(T, dy)
                if dx is not None and T+dx <= W: T, y = T+dx, y-dy
        steps += 1
        if y - G(T) < sig0: bad += 1
    # bring x back to T0 via the cheapest legal path is path dependent; check inequality (iv) instead
    assert y0 - y <= G(T0) - G(T), "(iv) violated"
print("\nFIXED rule: %d steps over 300 random walks, slack-decrease events: %d, (iv) assertions all passed" % (steps, bad))
