"""Exact finite checks for Jeśmanowicz's equation. Uses only the Python standard library."""
from math import gcd, isqrt

W_BOUND = 1 << 16
C_BOUND = 1 << 16


def triangles(limit):
    """Primitive triples (odd, even, hypotenuse), unordered, through limit."""
    for u in range(2, isqrt(limit) + 1):
        vmax = min(u - 1, isqrt(limit - u*u))
        for v in range(1 + u % 2, vmax + 1, 2):
            if gcd(u, v) == 1:
                yield u*u - v*v, 2*u*v, u*u + v*v


def small_exponents():
    # Test every triangle, including every possible common scale.
    count = 0
    for a, b, c in triangles(W_BOUND):
        for n in range(1, W_BOUND // c + 1):
            count += 1
            X, Y, W = n*a, n*b, n*c
            powers = {Y**s: s for s in range(1, 16)}
            for z in range(2, 9):
                goal = W**z
                for x in range(1, 2*z):
                    y = powers.get(goal - X**x)
                    if y and (x, y, z) != (2, 2, 2):
                        raise ArithmeticError((X, Y, W, x, y, z))
    print(f"Small exponents: {count} triangles, no exceptions.", flush=True)


def prime_powers(e):
    """Return (prime, exact exponent) for every prime dividing e."""
    p = 2
    while p*p <= e:
        if e % p == 0:
            v = 0
            while e % p == 0:
                e //= p
                v += 1
            yield p, v
        p += 1
    if e > 1:
        yield e, 1


def scales(factors, s, z):
    """All (e2,n) with e2 unitary in e and e2^s=n^(z-s)."""
    pairs = [(1, 1)]
    for p, v in factors:
        exponent, rem = divmod(s*v, z-s)
        if rem == 0:
            q, r = p**v, p**exponent
            pairs += [(b*q, n*r) for b, n in pairs]
    return pairs


def large_exponents():
    ntri = primitive = multiples = comparisons = 0
    for a, b, c in triangles(C_BOUND):
        ntri += 1
        for d, e in [(a, b), (b, a)]:
            factors = list(prime_powers(e))
            for z in range(9, 25):
                T, base = c**z, d**z
                for s in range(1, z):
                    for e2, n in scales(factors, s, z):
                        primitive += n == 1
                        multiples += n > 1
                        target = T - (e // e2)**s
                        power = base
                        for t in range(z+1, 2*z):
                            power *= d*n
                            comparisons += 1
                            if power == target:
                                raise ArithmeticError((d, e, c, n, t, s, z))
                            if power > target:
                                break
    print(f"Large exponents, s < z: {ntri} primitive triples, "
          f"{primitive} choices at n=1, {multiples} at n>1, "
          f"{comparisons} comparisons, no exceptions.", flush=True)

    # If s>z and z>=9, n=1 and z log c < 30.
    count = 0
    for a, b, c in triangles(29):
        for d, e in [(a, b), (b, a)]:
            for z in range(9, 19):
                for t in range(z+1, 2*z):
                    for s in range(z+1, t+1):
                        count += 1
                        if d**t + e**s == c**z:
                            raise ArithmeticError((d, e, c, 1, t, s, z))
    print(f"Large exponents, s > z: {count} comparisons, no exceptions.", flush=True)


if __name__ == "__main__":
    small_exponents()
    large_exponents()
