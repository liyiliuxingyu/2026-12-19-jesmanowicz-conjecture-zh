"""Independent rational checks for Sections 3 and 4.4, with z < x < y."""

from fractions import Fraction as F
from math import gcd


def logs(v):
    # Enclose log(v) by truncating 2*atanh((v-1)/(v+1)).
    q = (F(v) - 1) / (F(v) + 1)
    assert 0 <= q < 1
    lo = 2 * sum(q**i / i for i in range(1, 241, 2))
    return lo, lo + 2 * q**241 / (241 * (1 - q*q))


def small():
    triples = [(a, b, c) for c in range(5, 23)
               for a in range(1, c) for b in range(1, c)
               if a*a + b*b == c*c and gcd(a, b) == 1]
    tests = 0
    for a, b, c in triples:
        for z in range(2, 9):
            if c*c >= 2**(z+1):
                continue
            for x in range(z+1, 2*z):
                for y in range(x+1, 2*z):
                    assert a**x + b**y != c**z
                    tests += 1
    assert len(triples) == 6 and tests == 224
    print("PASS: 224 exponent tests on six ordered primitive triples.")


def large():
    h, v = F("0.79371"), F("1.87")
    assert h**3 > F(1, 2) and v > h
    assert v**3 > 3*h*h*v + 4 - 2*h**3
    assert logs(v)[1] / 2 < F(".313")
    s, t = F(".14150"), F(".05377")
    lower = 9 * (s+t-F(1, 6)) * logs(5)[0]
    # The coefficient of log(2) is negative.
    upper = (F(".313") + (F(1, 4)+F(7, 78))*logs(3)[1] - F(".256040")
             + (t-F(".20"))*logs(2)[0])
    assert lower > F(".414") and upper < F(".329")
    print(f"PASS: lower > .414, upper < .329 ({float(lower):.12f}, {float(upper):.12f}).")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the assertions are enabled.")
    small()
    large()
