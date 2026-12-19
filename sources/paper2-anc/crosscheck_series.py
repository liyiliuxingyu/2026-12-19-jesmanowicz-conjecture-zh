"""Independent Laurent expansion by Lagrange inversion, as in
Pineda Montoya, Hexagon 2612.02700, Section 5.1. All comparisons are exact.
"""
from fractions import Fraction as Q
from functools import cache
from math import gcd
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
from verify_certificates import coefficients, require


@cache
def choose(a,b):
    if b<0: return 0
    if b==0: return Q(1)
    return choose(a,b-1)*(a+1-b)/b

# coefficients computed in the variable w
def series(s,z,t,i,k,limit):
    h=t*(z-s)
    v=2*(t-z)
    co={}
    for r in range(limit//h+1):
        for m in range((limit-h*r)//v+1):
            if r==0: b=choose(Q(k,2),m)
            else:
                b=choose(Q(i+2*m,t)-1,r-1) * (i*choose(Q(k+s*r,2),m)+k*choose(Q(k+s*r,2)-1,m-1))/(r*t)
            if b:
                p=h*r+v*m
                co[p]=co.get(p,0) + (-1)**(r+m)*b
    return {d:x for d,x in co.items() if x}


def run(item):
    key, poly = item
    s,z,t=map(int,key.split('-'))
    J=max(i*z+t*(j+k) for i,j,k,a in poly)
    U=Q(next(i for i in range(1,10000) if (i**t << 16)>=10000**t),10000)
    R=Q(2,3)
    M=sum(abs(a)*Q(6,5)**i*Q(7,5)**k*(Q(3,2)**(i*z+t*(j+k))) for i,j,k,a in poly)
    K=32
    while M*(U/R)**(K+1)*10**18>=1:K+=16
    cols={(i,k):series(s,z,t,i,k,J+K) for i,k in {(i,k) for i,j,k,a in poly}}
    co={}
    for i,j,k,a in poly:
        p=i*z+t*(j+k)
        for m,b in cols[i,k].items():
            if m-p<=K:
                co[m-p]=co.get(m-p,0)+a*b
    co={n:y for n,y in co.items() if y}
    e=min(co)
    require(e>=1)
    lead=abs(co[e])*U**e
    err=sum(abs(b)*U**n for n,b in co.items() if n>e)+M*(U/R)**(K+1)
    require(lead>err and lead+err<1)
    scaled=coefficients(s,z,t,poly,J,K)
    for n in range(-J,K+1):
        require(co.get(n,0)==Q(scaled[n+J],(2*t)**(n+J)))
    choose.cache_clear()
    return len(scaled)


if __name__=="__main__":
    data = json.loads((ROOT/'certificates.json').read_text())
    count = terms = 0
    for z in range(2,9):
        for t in range(z+1,2*z):
            for s in range(1,z):
                if s <= z-z//gcd(z,t): continue
                count += 1
                key = f"{s}-{z}-{t}"
                terms += run((key,data[key]))
    print(f"{count} polynomials, {terms} Laurent coefficients, all matched exactly.")
