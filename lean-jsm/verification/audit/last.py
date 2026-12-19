"""Short integer recheck of the two exclusions at the end of Section 4.

We generate primitive triples by Euclid's parameters and locate adjacent
powers in a precomputed array. This is independent of the two Lean loops.
"""
from math import gcd
from bisect import bisect_right

if not __debug__:
    raise RuntimeError("Run without -O.")


def divisor_test():
    triples = tests = 0
    for f in range(2, 8):
        for g in range(1, f):
            c = f*f + g*g
            if c >= 64 or gcd(f,g) != 1 or (f-g) % 2 == 0:
                continue
            for a in (f*f-g*g, 2*f*g):
                b = f*f-g*g+2*f*g-a
                triples += 1
                for u in range(1,a+1):
                    if a % u:
                        continue
                    for z in range(9,15):
                        mod = b**(z+1)
                        for x in range(2,z):
                            tests += 1
                            assert pow(c,z,mod) != pow(u,x,mod)
    print("PASS:", triples, "ordered triples,", tests, "divisibility tests.")


def gap_test():
    trials = small = 0
    for z,cap,step in [(9,4096,8),(10,64,1),(11,64,1)]:
        powers = [j**z for j in range(cap+1)]
        for b in range(step,cap,step):
            for y in range(z+1,2*z):
                trials += 1
                N = b**y
                if N >= powers[-1]:
                    continue
                small += 1
                c = bisect_right(powers,N)
                assert powers[c-1] <= N <= powers[c]-c
    print("PASS:", trials, "positive-base tests,", small, "below the cap power.")


if __name__ == "__main__":
    divisor_test()
    gap_test()
