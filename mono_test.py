# Lemma M: de Casteljau with a MONOTONE rounding applied to the whole convex combination, on a NON-INCREASING
# coefficient sequence, is non-increasing in T. No guard bits, no eta<m condition. Adversarial test.
import random

def ghat(c, T, p, k=0, mode="ceil"):
    one = 1 << p
    w = [ci << k for ci in c]
    n = len(c) - 1
    for _ in range(n):
        nw = []
        for i in range(len(w)-1):
            num = (one - T)*w[i] + T*w[i+1]
            if mode == "ceil":    v = -((-num) // one)
            elif mode == "floor": v = num // one
            elif mode == "near":  v = (2*num + one) // (2*one)
            elif mode == "trunc_diff":   # Solidity-style: w_i + (T*(w_{i+1}-w_i)) / 2^p with truncation toward zero
                d = T*(w[i+1]-w[i]); q = abs(d)//one; v = w[i] + (q if d >= 0 else -q)
            nw.append(v)
        w = nw
    return -((-w[0]) >> k) if mode != "floor" else (w[0] >> k)

def rand_coeffs(n, monotone=True):
    mag = random.choice([1, 10, 10**3, 10**9, 2**40, 2**80])
    steps = [random.randrange(0, mag+1) * random.choice([0, 1, 1, 1]) for _ in range(n)]
    c = [random.randrange(-mag, mag+1) * random.choice([0, 1, 10])]
    for st in steps: c.append(c[-1] - st)       # non-increasing
    if not monotone:
        i = random.randrange(n+1); c[i] += random.randrange(1, mag+2)   # break monotonicity
    return c

random.seed(1)
tot = {m: [0, 0] for m in ("ceil", "floor", "near", "trunc_diff")}    # [checks, violations]
# 1) exhaustive over all T for small p, random coefficients, many degrees/guard bits
for _ in range(3000):
    n = random.randrange(1, 13); p = random.randrange(1, 9); k = random.choice([0, 0, 1, 3, 8])
    c = rand_coeffs(n)
    for mode in tot:
        prev = None
        for T in range(0, (1 << p) + 1):
            g = ghat(c, T, p, k, mode)
            if prev is not None:
                tot[mode][0] += 1
                if g > prev: tot[mode][1] += 1
            prev = g
# 2) large p, random T pairs and adjacent
for _ in range(3000):
    n = random.randrange(1, 13); p = random.choice([16, 40, 64, 80, 128]); k = random.choice([0, 5])
    c = rand_coeffs(n)
    for mode in tot:
        for _ in range(8):
            T = random.randrange(0, (1 << p)); T2 = min(1 << p, T + random.choice([1, 1, 2, 37, 10**6]))
            tot[mode][0] += 1
            if ghat(c, T2, p, k, mode) > ghat(c, T, p, k, mode): tot[mode][1] += 1
print("coefficients NON-INCREASING (certified):")
for mode, (a, b) in tot.items():
    print("  %-10s : %8d monotonicity checks, %d violations" % (mode, a, b))

# 3) sanity: with NON-monotone coefficients violations must be possible (test has teeth)
v = a_ = 0
for _ in range(3000):
    n = random.randrange(2, 9); p = random.randrange(2, 8); c = rand_coeffs(n, monotone=False)
    prev = None
    for T in range(0, (1 << p) + 1):
        g = ghat(c, T, p, 0, "ceil")
        if prev is not None:
            a_ += 1; v += (g > prev)
        prev = g
print("coefficients NOT monotone (control): %d checks, %d increases  (expected > 0)" % (a_, v))
