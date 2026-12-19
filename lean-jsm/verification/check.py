"""Verify 140 auxiliary polynomials using exact fractions. Python 3.10+, no packages."""
from fractions import Fraction as Q
from math import gcd
from pathlib import Path
import json

def require(ok):
    if not ok:
        raise ArithmeticError("certificate failed")

def binom(t, n):
    a=Q(1)
    for i in range(n):
        a=a*(t-i)/(i+1)
    return a

def upper(H,Y):
    # Round 2^(-H/Y) up to a dyadic rational. Only integer comparisons.
    lo,hi=0,2**22
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**Y*2**H >= 2**(22*Y):
            hi=mid
        else:
            lo=mid
    return Q(hi,2**22)

def verify(x,y,z,H,terms,*,details=False):
    require(H==(32 if (z,y)==(8,9) else 24))
    g=gcd(y,z)
    h,k=y-z,z-x
    Y,D=y//g,h//g
    q=upper(H,Y)
    r=Q(1,2) if Y>=5 else Q(3,8)
    require(0<q<r and q**Y*2**H>=1)
    require(r**(2*h*Y*k)*(1+r**(2*D))**(x*h)*Q(4,3)**(2*k)<Q(1,4)**(2*h))
    bound=Q(0)
    for a,n,b,e in terms:
        require(all(type(i) is int for i in (a,n,b,e)))
        require(a!=0 and b>=0 and e in (0,1) and n>=b+e)
        bound+=abs(a)*2*Q(5,4)**n/r**(n*Y-b*D)
    # Cauchy tail after the term of index L on |w| <= q.
    L=0
    tail=bound*(q/r)/(1-q/r)
    while tail>Q(1,2**110):
        L+=1
        tail*=q/r
    coef={}
    for a,n,b,e in terms:
        pole=Y*n-D*b
        for j in range((L+pole)//(Y*k)+1):
            if j and n==0:
                break
            f=Q(1) if j==0 else ((-1)**j*Q(n,j*h)*binom(Q(n-k*j,h)-1,j-1))
            if not f:
                continue
            t=Q(e+x*j,2)
            v=a*f
            for i,p in enumerate(range(Y*k*j-pole,L+1,2*D)):
                coef[p]=coef.get(p,0)+v
                v=v*(i-t)/(i+1)
                if not v:
                    break
    lead=min(i for i,t in coef.items() if t)
    require(1<=lead<=L)
    head=abs(coef[lead])*q**lead
    rest=tail+sum(abs(t)*q**i for i,t in coef.items() if i>lead)
    require(rest<head and head+rest<1)
    if details:
        return L, lead, q, coef[lead]*q**lead, rest
    return L,lead,rest/head,head+rest

def main():
    path=Path(__file__).with_name('certificates.jsonl')
    todo={(x,y,z) for z in range(2,9) for y in range(z+1,2*z) for x in range(1,z)}
    results=[]
    for ln in path.read_text(encoding='ascii').splitlines():
        x,y,z,H,terms=json.loads(ln)
        require(all(type(i) is int for i in (x,y,z,H)))
        todo.remove((x,y,z))
        L,s,ratio,total=verify(x,y,z,H,terms)
        results.append((x,y,z,L,s,ratio,total))
    require(not todo and len(results)==140)
    # Rounding here and only here is for displaying margins.
    print("z  count  max_L  max_lead  max_rest/head  max_total")
    for z in range(2,9):
        v=[w for w in results if w[2]==z]
        print(z,len(v),max(w[3] for w in v),max(w[4] for w in v),
              "%.8g"%max(w[5] for w in v),"%.8g"%max(w[6] for w in v))
    print("PASS: all 140 exponents, both inequalities checked with exact rationals.")

if __name__=='__main__':
    main()
