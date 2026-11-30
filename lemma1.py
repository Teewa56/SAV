import random, math
from fractions import Fraction
from math import comb
import numpy as np

n = 8

def build_curve(S):
    """Degree-8 Chebyshev interpolant of 1/u on [0.5,1.5], u=0.5+t, scaled by 2^S, as integer Bernstein coeffs."""
    k = np.arange(n+1)
    tn = 0.5*(1+np.cos((2*k+1)*np.pi/(2*(n+1))))      # Chebyshev nodes on [0,1]
    f = 1.0/(0.5+tn)
    A = np.polynomial.polynomial.polyfit(tn, f, n)     # power basis a_j
    # power -> Bernstein: b_i = sum_{j<=i} C(i,j)/C(n,j) a_j
    b = [sum(Fraction(comb(i,j), comb(n,j))*Fraction(float(A[j])) for j in range(i+1)) for i in range(n+1)]
    return [int(round(bi * 2**S)) for bi in b]

def exact_g(c, T, s):
    """exact value of Bernstein poly at t=T/2^s (Fraction)"""
    W = 2**s
    num = sum(c[i]*comb(n,i)*T**i*(W-T)**(n-i) for i in range(n+1))
    return Fraction(num, W**n)

def ghat(c, T, p):
    """fixed-point de Casteljau, ceil at every level, t = T/2^p"""
    one = 1 << p
    w = list(c)
    for lvl in range(n):
        # c_i + ceil(T*(c_{i+1}-c_i)/2^p)  ; ceil via -floor(-N/2^p) (Python // is floor)
        w = [w[i] + (-((-T*(w[i+1]-w[i])) // one)) for i in range(len(w)-1)]
    return w[0]

def certify(c, width, S_dummy=None):
    # scaled first differences n/(width) * (c_{i+1}-c_i) must be in [-M,-m]
    d = [Fraction(n*(c[i+1]-c[i]), width) for i in range(n)]
    d2 = [c[i+2]-2*c[i+1]+c[i] for i in range(n-1)]
    return d, d2

for S in (40, 80):
    s = S                      # domain width = 2^S grid units, a = 2^(S-1)  -> x in [0.5,1.5]*2^S
    width = 2**s
    c = build_curve(S)
    d, d2 = certify(c, width)
    assert all(x < 0 for x in d), "not monotone"
    assert all(x >= 0 for x in d2), "not convex"
    m = min(-x for x in d); M = max(-x for x in d)
    print(f"\n=== S={S}  (domain width 2^{s}) ===")
    print("certified m = %.5f, M = %.5f   (true |g'| range for 1/u : [0.4444, 4.0])" % (float(m), float(M)))
    print("convex: min 2nd difference / 2^S = %.5f" % (float(min(d2))/2**S))
    E_bound = n*(1 - Fraction(1, 2**s))
    print("Lemma-1 bound E < n(1-2^-p) = %.6f" % float(E_bound))
    # exact-t case: p = s, T = x - a
    random.seed(1)
    emax = Fraction(0); emin = Fraction(10**9)
    xs = [random.randrange(0, width+1) for _ in range(30000)]
    xs += list(range(0, 2000)) + list(range(width-2000, width+1))
    xs += [random.randrange(0, width+1) for _ in range(20000)]
    for T in xs:
        e = ghat(c, T, s) - exact_g(c, T, s)
        emax = max(emax, e); emin = min(emin, e)
    print("empirical e(x) over %d points: min = %.4f, max = %.4f" % (len(xs), float(emin), float(emax)))
    assert emin >= 0 and emax <= E_bound
    Estar = float(emax)/float(m)
    print("using E=n=8:  Delta* = E/m = %.2f grid units;  E<m ? %s" % (8/float(m), 8 < m))
    # approximation error vs 2^S/u
    worst = 0.0
    for j in range(0, 20001):
        T = j*width//20000
        u = 0.5 + T/width
        approx = float(exact_g(c, T, s)) / 2**S
        worst = max(worst, abs(approx - 1/u))
    print("max |g - 2^S/u| / 2^S (relative to scale) = %.3e  -> about %.3e units" % (worst, worst*2**S))
    # test theorem (i): monotone above Delta*, and two-sided bound
    D = math.ceil(8/float(m))
    bad = 0; viol = 0
    for _ in range(20000):
        T1 = random.randrange(0, width-D-1)
        T2 = T1 + D + 1 + random.randrange(0, min(width-T1-D-1, 10**6)+1)
        diff = ghat(c, T1, s) - ghat(c, T2, s)
        dx = T2-T1
        if not (diff > 0): bad += 1
        if not (float(m)*dx - 8 - 1e-6 <= diff <= float(M)*dx + 8 + 1e-6): viol += 1
    print("theorem (i) at scale > Delta*: non-monotone cases = %d, bound violations = %d (of 20000)" % (bad, viol))
    # how often is g_hat NOT monotone at scale 1..Delta*
    nm = 0
    for _ in range(20000):
        T1 = random.randrange(0, width-2)
        if ghat(c, T1, s) - ghat(c, T1+1, s) <= 0: nm += 1
    print("adjacent-grid pairs with g_hat(x) <= g_hat(x+1): %d / 20000" % nm)
