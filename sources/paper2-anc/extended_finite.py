"""Exact finite enumeration in Section 7. Run with the exponent and log2(B)."""
from argparse import ArgumentParser
from math import isqrt
from multiprocessing import Pool


def root(a, k):
    """Exact k-th root rounded down. The initial estimate is corrected in integers."""
    if a < 2 or k == 1:
        return a
    r = int(a**(1/k))
    while r**k > a:
        r -= 1
    while (r + 1)**k <= a:
        r += 1
    return r


def block(args):
    z, t, first, stop = args
    ratio = t/z
    triangles = 0
    for x in range(first, stop):
        xt = x**t
        # The estimate is only a starting value. Both inequalities are exact.
        w = int(x**ratio) + 1
        while (w-1)**z > xt:
            w -= 1
        while w**z <= xt:
            w += 1
        y2 = w*w - x*x
        y = isqrt(y2)
        if y*y != y2:
            continue
        triangles += 1
        gap = w**z - xt
        for s in range(1, z):
            if y**s == gap:
                raise ArithmeticError((x, y, w, t, s, z))
    return t, stop - first, triangles


def large_s(z):
    # Lemma 2.1 bounds W for s > z.
    for w in range(1, (1 << ((z + 2)//2)) + 1):
        for x in range(1, w):
            y2 = w*w - x*x
            y = isqrt(y2)
            if y*y != y2:
                continue
            for t in range(z+1, 2*z):
                for s in range(z+1, t+1):
                    if x**t + y**s == w**z:
                        raise ArithmeticError((x, y, w, t, s, z))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("z", type=int, choices=range(9, 13))
    parser.add_argument("bits", type=int)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    z, bits = args.z, args.bits
    if not 2*z-1 <= bits <= 31 or args.jobs < 1:
        parser.error("Require 2*z-1 <= bits <= 31 and jobs >= 1")
    top = 1 << (bits*z)
    limits = {t: root(top-1, t) for t in range(z+1, 2*z)}
    size = 500_000
    parts = [(z,t,x,min(x+size,n+1)) for t,n in limits.items()
             for x in range(1,n+1,size)]
    if args.jobs == 1:
        results = list(map(block, parts))
    else:
        with Pool(args.jobs) as pool:
            results = pool.map(block, parts, chunksize=1)
    count = right = 0
    for t, limit in limits.items():
        total = sum(n for u,n,_ in results if u == t)
        triangles = sum(m for u,_,m in results if u == t)
        if total != limit or not (limit**t < top <= (limit+1)**t):
            raise ArithmeticError("Incomplete enumeration")
        print(f"t={t} X tested={total} right triangles={triangles}", flush=True)
        count += total
        right += triangles
    large_s(z)
    print(f"z={z} W<=2^{bits}: X tested={count} right triangles={right}, no exceptions.")


if __name__ == "__main__":
    main()
