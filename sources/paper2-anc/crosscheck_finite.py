"""Independent checks of the finite ranges by squared legs and exact roots."""
from functools import lru_cache
from math import gcd, isqrt
from extended_finite import root


def direct(bound):
    # Preselect residues of X for which W^2-X^2 is a square modulo m.
    m = 16*3*5*7
    squares = [x*x % m for x in range(m)]
    ok = set(squares)
    allowed = {r: [i for i,v in enumerate(squares) if (r-v) % m in ok]
               for r in ok}
    for w in range(1, bound+1):
        w2 = w*w
        max_x = isqrt(w2//2)
        for a in allowed[w2 % m]:
            if a > max_x:
                break
            for x in range(a or m, max_x+1, m):
                y2 = w2-x*x
                y = isqrt(y2)
                if y*y == y2:
                    yield x,y,w


@lru_cache(maxsize=None)
def scales(b):
    # b^s=n^(z-s) iff b is a k-th power for k=(z-s)/gcd(z,s).
    # Cache the list of exact roots as it is used for many legs.
    rows = []
    for k in range(1,24):
        if b > 1 and (1 << k) > b:
            break
        v = root(b,k)
        if v**k != b:
            continue
        for z,s,r in signatures[k]:
            rows.append((z,s,v**r))
    return rows


signatures = {k: [] for k in range(1,24)}
for z in range(9,25):
    for s in range(1,z):
        g = gcd(z,s)
        signatures[(z-s)//g].append((z,s,s//g))


def main():
    count = tests = 0
    legs = []
    for x,y,w in direct(65536):
        count += 1
        if gcd(x,y) == 1:
            legs.extend(((x,y,w),(y,x,w)))
        P = [x**i for i in range(1,16)]
        Q = [y**i for i in range(1,16)]
        for z in range(1,9):
            target = w**z
            for i,p in enumerate(P,1):
                for j,q in enumerate(Q,1):
                    tests += 1
                    if p+q == target and (i,j,z) != (2,2,2):
                        raise ArithmeticError((x,y,w,i,j,z))
    print(f"Direct integer triangles: {count} primitive {len(legs)//2} tests {tests}", flush=True)
    n1 = nmore = extra = checked = other = 0
    for d,e,c in legs:
        divisors = []
        for i in range(1,isqrt(e)+1):
            if e%i == 0:
                divisors.append(i)
                if i*i != e:
                    divisors.append(e//i)
        for b in divisors:
            rows = scales(b)
            if b == 1:
                n1 += len(rows)
            elif gcd(e//b,b) == 1:
                nmore += len(rows)
            else:
                extra += len(rows)
            for z,s,n in rows:
                X,Y,W = d*n,e*n,c*n
                # Test the original equation. Residue disagreement proves
                # inequality. For each match compare the full integers.
                mod = 65521
                r = X % mod
                lhs = pow(r,z,mod)
                rhs = (pow(W,z,mod)-pow(Y,s,mod)) % mod
                for t in range(z+1,2*z):
                    checked += 1
                    lhs = lhs*r % mod
                    if lhs == rhs and X**t+Y**s == W**z:
                        raise ArithmeticError((X,Y,W,t,s,z))
        for z in range(9,25):
            C = c**z
            for t in range(z+1,2*z):
                target = C - d**t
                for s in range(z,t+1):
                    other += 1
                    if e**s == target:
                        raise ArithmeticError((d,e,c,t,s,z))
    print(f"s<z: n=1 {n1} n>1 {nmore} extra {extra} comparisons {checked}")
    print(f"s>=z: comparisons {other}")


if __name__ == "__main__":
    main()
