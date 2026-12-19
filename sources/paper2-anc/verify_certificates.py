"""Exact Runge certificate verifier. No numerical approximations or third-party packages."""
from fractions import Fraction as F
from math import gcd
from pathlib import Path
import argparse
import json

W_BOUND = 1 << 16


def signatures():
    for z in range(2, 9):
        for t in range(z + 1, 2*z):
            for s in range(z - z//gcd(z,t) + 1, z):
                yield s, z, t


def require(ok):
    if not ok:
        raise ArithmeticError("Certificate check failed")


def powers_at_degree(P, n, k, rhs):
    """Solve [x^n]P_1^k = rhs. Store [x^n]P_1^i in P[i][n]."""
    # First, multiply the successive powers with [x^n]P_1 temporarily zero.
    for i in range(2, len(P)):
        P[i][n] = P[i-1][n] + sum(P[i-1][j]*P[1][n-j] for j in range(1,n))
    # The true coefficient a enters the ith power with multiplier i.
    a, r = divmod(rhs - P[k][n], k)
    require(r == 0)
    for i in range(1, len(P)):
        P[i][n] += i*a


def coefficients(s, z, t, poly, J, K):
    """Return c_b L^(J+b) for -J <= b <= K, where L=2t and P=sum c_b w^b."""
    h, v, L, N = t*(z-s), 2*(t-z), 2*t, J+K
    D = [[1] + [0]*N for _ in range(t+1)]
    T = [[1] + [0]*N for _ in range(max(2,s)+1)]
    # Substitute w=Lx. Both arrays are ordinary power series in x.
    for n in range(1,N+1):
        powers_at_degree(D, n, t, -L**h * T[s][n-h] if n >= h else 0)
        powers_at_degree(T, n, 2, -L**v * D[2][n-v] if n >= v else 0)
    mixed = {}
    out = [0]*(N+1)
    for i,j,k,a in poly:
        p = i*z + t*(j+k)
        if k and i not in mixed:
            mixed[i] = [sum(D[i][r] * T[1][n-r] for r in range(n+1))
                        for n in range(N+1)]
        V = mixed[i] if k else D[i]
        factor = a * L**(J-p)
        for n in range(K+p+1):
            out[J-p+n] += factor * V[n]
    return out


def verify(s,z,t,poly):
    require(poly and all(len(row) == 4 and all(type(b) is int for b in row)
                         for row in poly))
    require(all(0 <= i < t and j >= 0 and k in (0,1) for i,j,k,a in poly))
    R = F(2,3)
    U = F(next(b for b in range(1,10001) if W_BOUND*b**t >= 10000**t),10000)
    require(0 < U <= F(1,2))
    J = max(i*z + t*(j+k) for i,j,k,a in poly)
    M = sum(abs(a)*F(6,5)**i * F(7,5)**k / R**(i*z+t*(j+k))
            for i,j,k,a in poly)
    K = 32
    while M * (U/R)**(K+1) >= F(1,10**18):
        K += 16
    tail = M * (U/R)**(K+1)
    C = coefficients(s,z,t,poly,J,K)
    require(all(c == 0 for c in C[:J+1]))
    e = next(b for b in range(1,K+1) if C[J+b])
    def weight(b):
        return abs(C[J+b]) * U**b / (2*t)**(J+b)
    lead = weight(e)
    rest = sum(weight(b) for b in range(e+1,K+1)) + tail
    require(rest < lead and lead + rest < 1)
    return len(poly), J, K, lead + rest, rest/lead


def unique_pairs(rows):
    data = dict(rows)
    require(len(data) == len(rows))
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ledger", nargs="?", type=Path,
                        default=Path(__file__).with_name("certificates.json"))
    args = parser.parse_args()
    ledger = json.loads(args.ledger.read_text(encoding="utf-8"),
                        object_pairs_hook=unique_pairs)
    # The exponent triples are derived independently of the data.
    expected = {"%d-%d-%d" % sig for sig in signatures()}
    require(len(expected) == 114 and set(ledger) == expected)
    for z in range(2,9):
        cases = [sig for sig in signatures() if sig[1] == z]
        results = [verify(*sig,ledger['%d-%d-%d'%sig]) for sig in cases]
        terms, J, K, values, ratios = zip(*results)
        print(f"z={z}  cases={len(cases)}  terms={sum(terms)}  max J={max(J)}  "
              f"max K={max(K)}  max bound (millionths, rounded up)={-(-10**6*max(values)//1)}  "
              f"max ratio (millionths, rounded up)={-(-10**6*max(ratios)//1)}", flush=True)
    print("All certificates passed.")


if __name__ == "__main__":
    main()
