"""Reproduce the search for Runge polynomials. This is not needed for verification.

Run from the directory containing this file with Python 3.12, python-flint 0.9.0, fpylll 0.6.4
and cysignals 1.12.6. The search writes a separate candidate ledger to stdout.
LLL output can depend on the installed libraries. Check each resulting ledger
with verify_certificates.py before use.
"""
import json
from math import gcd
from multiprocessing import Pool

from flint import fmpz_mat as M, fmpq_mat as Q, fmpq_series as S, fmpq as F, ctx
from fpylll import IntegerMatrix, LLL

import verify_certificates as checks


def reduce_rows(matrix):
    """Return a short basis and the unimodular transformation producing it."""
    X = IntegerMatrix.from_matrix([list(map(int, row)) for row in matrix.tolist()])
    U = IntegerMatrix.identity(matrix.nrows())
    LLL.reduction(X, U, delta=.97, method='wrapper')
    return M([list(map(int,row)) for row in X]), M([list(map(int,row)) for row in U])


def expansions(s, z, t, size):
    """Lift the two defining equations by Newton iteration at D=T=1."""
    ctx.cap = size
    w = S([0,1])
    u, v = w**(t*(z-s)), w**(2*(t-z))
    D = T = S([1])
    for _ in range((size-1).bit_length()):
        a, b = t*D**(t-1), s*u*T**(s-1)
        c, d = 2*v*D, 2*T
        y, r = D**t+u*T**s-1, T**2+v*D**2-1
        det = a*d-b*c
        D, T = D-(d*y-b*r)/det, T-(a*r-c*y)/det
    if D**t+u*T**s-1 or T**2+v*D**2-1:
        raise ArithmeticError("Newton iteration did not converge")
    return {(i,k): D**i*T**k for i in range(t) for k in range(2)}


def lattices(s,z,t,extra,K):
    """Cancel the nonpositive powers, one residue class at a time."""
    step, d = gcd(t*(z-s),2*(t-z)), gcd(z,t)
    cap = ((t-1)*z+t)//d + extra*step
    V = expansions(s,z,t,cap+K+1)
    for residue in range(0,step,d):
        mons = sorted((i*z+t*(j+k), i, j, k)
                      for i in range(t) for k in range(2)
                      for j in range((cap-i*z)//t-k+1)
                      if (i*z+t*(j+k)-residue)%step == 0)
        if not mons:
            continue
        J = max(m[0] for m in mons)
        neg = Q([[V[i,k][b+p] if b+p>=0 else F(0) for b in range(-J,1,step)]
                 for p,i,j,k in mons])
        null, dim = neg.numer_denom()[0].transpose().nullspace()
        if dim == 0:
            continue
        # Saturate the rational kernel via Hermite normal form.
        C = M([row[:dim] for row in null.tolist()])
        C = C / gcd(*(int(x) for x in C.entries()))
        H = M(list(reversed(C.tolist()))).hnf()
        H = M(H.tolist()[:dim])
        Z, den = (C*H.inv()).transpose().numer_denom()
        if den != 1:
            raise ArithmeticError("Kernel not integral")
        Z = reduce_rows(Z)[0]
        pos = Q([[V[i,k][b+p] for b in range(1,K+1)] for p,i,j,k in mons])
        yield mons, Z, Z*pos


def candidates(mons, Z, A, U, strength, bias):
    # Append scaled, rounded coordinates measuring the positive powers.
    target = [U**(i+1) for i in range(A.ncols())]
    first = next((i for i,col in enumerate(zip(*A.tolist())) if any(col)),None)
    if first is None:
        return
    scales = [q * (1<<strength) / (1 << (bias if i==first else 0))
              for i,q in enumerate(target)]
    augmented = []
    for row, prod in zip(Z.tolist(),A.tolist()):
        qvals = (a*b+F(1,2) for a,b in zip(prod,scales))
        augmented.append(list(map(int,row))+[int(q.numerator//q.denominator) for q in qvals])
    Sred, C = reduce_rows(M(augmented))
    for w, v in zip((C*A).tolist(),Sred.tolist()):
        vals = [abs(x)*u for x,u in zip(w,target) if x]
        if not vals:
            continue
        lead, rest = vals[0], sum(vals[1:])
        criterion = max(float(lead+rest),float(rest/lead))
        poly = [[i,j,k,int(c)] for (p,i,j,k),c in zip(mons,v) if c]
        size = sum(20+abs(r[-1]).bit_length() for r in poly)
        yield criterion, size, poly


def discover(sig):
    s,z,t = sig
    U = F(next(i for i in range(1,10001) if checks.W_BOUND*i**t>=10000**t),10000)
    special = sig in ((1,8,9),(3,8,9))
    for extra in ([57] if special else [2,5,9,15,25,36,48,59]):
        for mons, Z, A in lattices(s,z,t,extra,100 if special else 60):
            strength = 112 if special else min(190,16+max(abs(int(x)).bit_length() for x in Z.entries()))
            choices = []
            for bias in ([6] if special else [4,1]):
                for cost, size, poly in candidates(mons,Z,A,U,strength,bias):
                    if cost <= .8:
                        choices.append((cost if special else size,cost,poly))
            for _, _, poly in sorted(choices):
                try:
                    checks.verify(s,z,t,poly)
                except (ArithmeticError, StopIteration):
                    continue
                return '%d-%d-%d'%sig, poly
    raise RuntimeError(f"No certificate found for {sig} with these search settings")


if __name__ == '__main__':
    with Pool(3) as pool:
        ledger = dict(pool.map(discover,checks.signatures(),chunksize=1))
    print('{\n'+',\n'.join('  "' + key +'": '+json.dumps(poly,separators=(',',':'))
                            for key,poly in ledger.items())+'\n}')
