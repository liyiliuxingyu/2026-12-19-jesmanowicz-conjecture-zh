"""Alternative check at z=8 with valuation threshold 8 and slope 16/35.

For 1 <= s <= 4 use c < 2^28 and e1^s <= e^4 < c^4 < d^8 < d^t.
Thus division of c^8 by d^t forces the quotient n^(t-8) and remainder
e1^s. For 5 <= s <= 7, primes of e1 have multiplicity at least five
and those of e2 have multiplicity at least ceil(s/(8-s)) >= 2 in the
product of the summands. The cost (2/3) v_p(e) gives c < 2^16.
The numerical inequalities are checked in constants.py. For s>8 use
Lemma 2.1 and check the larger range c <= 43.
"""
from math import gcd, isqrt
from extended_finite import root


def main():
    limit = 1 << 28
    primitives = quotients = small = large = 0
    for u in range(2, isqrt(limit)+1):
        for v in range(1+u%2, min(u-1, isqrt(limit-u*u))+1, 2):
            if gcd(u,v) != 1:
                continue
            primitives += 1
            c = u*u + v*v
            a, b = u*u-v*v, 2*u*v
            C = c**8
            for d,e in ((a,b), (b,a)):
                D = d**9
                for t in range(9,16):
                    if D >= C:
                        break
                    quotients += 1
                    q, r = divmod(C,D)
                    D *= d
                    if not 0 < r <= e**4:
                        continue
                    n = root(q,t-8)
                    if n**(t-8) != q:
                        continue
                    for s in range(1,5):
                        small += 1
                        if r*n**(8-s) == e**s:
                            raise ArithmeticError((d,e,c,n,t,s,8))
                if c <= 65536:
                    for k in range(1, isqrt(e)+1):
                        if e % k:
                            continue
                        # Count both members of the divisor pair, even for a square.
                        for b2 in (k, e//k):
                            for s in range(5,8):
                                m = b2**s
                                n = root(m,8-s)
                                if n**(8-s) != m:
                                    continue
                                target = C - (e//b2)**s
                                D = d**8
                                for t in range(9,16):
                                    large += 1
                                    D *= d*n
                                    if D == target:
                                        raise ArithmeticError((d,e,c,n,t,s,8))
                                    if D > target:
                                        break
                if c <= 43:
                    for t in range(9,16):
                        for s in range(9,t+1):
                            if d**t + e**s == C:
                                raise ArithmeticError((d,e,c,1,t,s,8))
    print(f"z=8: primitive triangles={primitives}, divisions={quotients}, "
          f"comparisons for s<=4 after sieve={small}, for 5<=s<=7={large}, no exceptions.")


if __name__ == "__main__":
    main()
