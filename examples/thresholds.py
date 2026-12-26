"""Certify the paper's finite examples using integers and rational arithmetic."""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

# f is strictly increasing above 1. Keep the root in an open interval.
lo, hi = F(1), F(2)
for _ in range(144):
    m = (lo + hi) / 2
    if m**3 < m + 1:
        lo = m
    else:
        hi = m
assert lo**3 < lo + 1 and hi**3 > hi + 1

def run(w, n):
    for _ in range(n):
        w = "".join(("1", "2", "01")[int(x)] for x in w)
    return w

def counts(w):
    return tuple(w.count(str(i)) for i in range(3))

def wire(w, t):
    a, b, c = counts(w)
    return a + b*t + c*t*t

def floor(q):
    return q.numerator // q.denominator

def certified_decimal(l, r):
    a, b = (floor(q*1000 + F(1, 2)) for q in (l, r))
    assert a == b
    return f"{a//1000}.{a%1000:03d}"

seed = run("0", 9)
u, v = "1121", "2201"
assert seed == "011212201" and u in seed and v in seed
assert counts(u) == (0, 3, 1) and counts(v) == (1, 1, 2)
print("S^9(0) =", seed)
print("n    1121    2201     gap   bins at origin zero")
for n, expected in [(7, [41, 41]), (8, [54, 55])]:
    (l, r), (s, t) = [(wire(run(w, n), lo), wire(run(w, n), hi)) for w in (u, v)]
    assert [floor(l), floor(s)] == [floor(r), floor(t)] == expected
    assert s-r < F(1)/hi**(8-n) <= F(1)/lo**(8-n) < t-l
    print(n, certified_decimal(l, r), certified_decimal(s, t),
          certified_decimal(s-r, t-l), " ", *expected, sep="  ")

# If d = 2^k then h=1 is sufficient just when k >= rho^(8-n).
# At n = 8 the right hand side is exactly 1.
for k, n in [(1, 8), (2, 6), (3, 5), (4, 4)]:
    assert hi**(8-n) <= k < lo**(9-n)
    print(f"d = {2**k:2d}   first uniform tick = {n}")
