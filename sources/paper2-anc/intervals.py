"""Exact modular and interval check for the optional signatures (s,12,13)."""
from fractions import Fraction as F
from math import isqrt

from verify_certificates import coefficients, require


def residues(poly, s, p):
    """Image of P on all points of the two equations modulo p."""
    roots = [[] for _ in range(p)]
    for y in range(p):
        roots[y*y % p].append(y)
    W12 = [pow(i, 12, p) for i in range(p)]
    X13 = [pow(i, 13, p) for i in range(p)]
    Ys = [pow(i, s, p) for i in range(p)]
    max_exp = max(max(i, j) for i, j, k, a in poly)
    tab = [[pow(x, b, p) for b in range(max_exp+1)] for x in range(p)]
    ans = set()
    terms = [(i, j, k, a % p) for i, j, k, a in poly if a % p]
    for w in range(p):
        for x in range(p):
            for y in roots[(w*w - x*x) % p]:
                if (X13[x] + Ys[y] - W12[w]) % p == 0:
                    V, T, S = tab[x], tab[w], (1, y)
                    ans.add(sum(a*V[i]*T[j]*S[k] for i, j, k, a in terms) % p)
    return ans


def sieve(poly, s, bound):
    """Sieve all integers in the certified range, stopping with at most two if possible."""
    m = range(-bound, bound+1)
    for p in range(2, 500):
        if not all(p % d for d in range(2, isqrt(p)+1)):
            continue
        keep = residues(poly, s, p)
        m = [v for v in m if v % p in keep]
        if len(m) <= 2:
            break
    return p, m


def expansion(s, poly):
    """Compute the polynomial part of P in x=w/U and an upper bound for the tail."""
    t, z = 13, 12
    require(poly and all(len(row) == 4 and all(type(b) is int for b in row) for row in poly))
    require(all(0 <= i < t and j >= 0 and k in (0, 1) for i, j, k, a in poly))
    R, U = F(2, 3), F(1915, 10000)
    require(U**t * 2**31 >= 1 and U <= F(1, 2))
    J = max(i*z + t*(j+k) for i, j, k, a in poly)
    M = sum(abs(a)*F(6, 5)**i * F(7, 5)**k/R**(i*z + t*(j+k)) for i, j, k, a in poly)
    K = 200
    while M*(U/R)**(K+1) >= F(1, 10**53):
        K += 16
    tail = M*(U/R)**(K+1)
    C = coefficients(s, z, t, poly, J, K)
    require(all(c == 0 for c in C[:J+1]))
    e = next(b for b in range(1, K+1) if C[J+b])
    Q = [C[J+b]*U**b/(2*t)**(J+b) for b in range(K+1)]
    return U, Q, tail, e


def check_W(W, s):
    """Direct check of the integer hypotenuse W, with X^13 in the required interval."""
    goal = W**12
    low, high = 0, W
    while low+1 < high:
        m = (low+high)//2
        if m**13 < goal:
            low = m
        else:
            high = m
    while low**13 > goal - W**s:
        Y2 = W*W - low*low
        Y = isqrt(Y2)
        require(Y*Y != Y2 or low**13 + Y**s != goal)
        low -= 1


def exclude_integer(Q, U, tail, e, m, s):
    # For m=0, divide by x^e. The new tail is still bounded by tail for 0 < x <= 1.
    P = Q.copy()
    P[0] -= m
    if m == 0:
        P = P[e:]
    H = 2**240
    C = [(a*H)//1 for a in reversed(P)]
    E = -((-tail*H)//1)
    todo = [(0, 1, 1)]
    count = checks = 0
    while todo:
        a, b, d = todo.pop()
        count += 1
        require(d <= H)
        # Evaluate H*P on [a/d,b/d]. Each coefficient lies in [c,c+1].
        lo = hi = 0
        for c in C:
            lo = c + lo*(a if lo >= 0 else b)//d
            hi = c + 1 - ((-hi)*(b if hi >= 0 else a)//d)
        if lo > E or hi < -E:
            continue
        if a:
            # Transform the entire closed interval by W = (Ux)^(-13).
            first = max(2**31+1, -((-(d/U/b)**13)//1))
            last = (d/U/a)**13//1
            if last-first <= 3:
                for W in range(first, last+1):
                    check_W(W, s)
                    checks += 1
                continue
        todo.extend([(2*a, a+b, 2*d), (a+b, 2*b, 2*d)])
    return count, checks


def test(s, poly):
    U, Q, tail, e = expansion(s, poly)
    bound = (sum(map(abs, Q)) + tail)//1
    p, m = sieve(poly, s, bound)
    counts = [exclude_integer(Q, U, tail, e, v, s) for v in m]
    print(f"s={s}  terms={len(poly)}  |P|<={bound}  last prime={p}  "
          f"residual values={m}  (intervals, W tests)={counts}", flush=True)
