import random
from fractions import Fraction
from math import comb
exec(open('lemma1.py').read().split("for S in (40, 80):")[0])
Wd = 10**24
cS = build_curve(80)
# slope bound must use the ACTUAL width
d = [Fraction(n*(cS[i+1]-cS[i]), Wd) for i in range(n)]
M = float(max(-x for x in d)); m = float(min(-x for x in d))
print("with width 1e24: m = %.5f  M = %.5f" % (m, M))
for p in (64, 72, 80, 96, 128):
    one = 1 << p
    random.seed(11)
    mx = 0.0
    pts = [random.randrange(0, Wd+1) for _ in range(4000)] + list(range(0,300)) + [Wd-k for k in range(300)]
    for x_off in pts:
        T = (x_off * one) // Wd
        num = sum(cS[i]*comb(n,i)*x_off**i*(Wd-x_off)**(n-i) for i in range(n+1))
        e = float(ghat(cS, T, p) - Fraction(num, Wd**n))
        assert e >= 0, ("negative error", p, x_off, e)
        mx = max(mx, e)
    eps_t = Wd/one
    B = 8 + M*eps_t
    print("p=%3d: max e = %.5g  <=  n+M*eps_t = %.5g ?  %s   | p needed for M*eps_t<=1: >= %.1f" % (p, mx, B, mx <= B, __import__('math').log2(M*Wd)))
