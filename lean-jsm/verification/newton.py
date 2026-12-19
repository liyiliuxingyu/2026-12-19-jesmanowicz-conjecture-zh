"""Optional second series check via Newton iteration, using python-flint 0.9.0."""
import json
from pathlib import Path
from math import gcd
from flint import ctx, fmpq, fmpq_series

def verify_independent(x,y,z,H,terms):
    g=gcd(y,z)
    Y,D=y//g,(y-z)//g
    h,k=y-z,z-x
    debt=max(n*Y-b*D for a,n,b,e in terms)
    # Use different radii and tail cutoff from check.py.
    r=fmpq(1,2) if Y>4 else fmpq(2,5)
    j=1
    while (j**Y)*(2**H)<(2**16)**Y:
        j+=1
    q=fmpq(j,2**16)
    if not (q<r and q**Y*2**H>=1):raise ArithmeticError
    if r**(2*h*Y*k)*(1+r**(2*D))**(h*x)*fmpq(4,3)**(2*k)>=fmpq(1,4)**(2*h):
        raise ArithmeticError
    M=sum(abs(a)*3**n for a,n,b,e in terms)/r**debt
    end=50
    while M*(q/r)**(end+1)/(1-q/r)>fmpq(1,2**90):
        end+=20
    ctx.cap=debt+end+1
    w=fmpq_series([0,1])
    a=(1-w**(2*D)).sqrt()
    u=w**(Y*k)*a**x
    p=fmpq_series([1])
    for _ in range(ctx.cap.bit_length()):
        p-=(p**(k+h)-p**k+u)/((h+k)*p**(k+h-1)-k*p**(k-1))
    if (p**(k+h)-p**k+u).length() or p[0]!=1:raise ArithmeticError
    pp=[p**i for i in range(1+max(b[1] for b in terms))]
    s=sum(A*pp[n]*(a if e else 1)*w**(debt-Y*n+D*b) for A,n,b,e in terms)
    if s.prec<ctx.cap or not s.length() or s.valuation()<=debt:raise ArithmeticError
    first=s.valuation()
    lead=abs(s[first])*q**(first-debt)
    rest=M*(q/r)**(end+1)/(1-q/r)
    for i in range(debt+end,first,-1):
        rest+=abs(s[i])*q**(i-debt)
    if not (rest<lead and lead+rest<1):raise ArithmeticError
    return first-debt

if __name__=='__main__':
    vs=[]
    path=Path(__file__).with_name('certificates.jsonl')
    for line in path.read_text(encoding='ascii').splitlines():
        vs.append(verify_independent(*json.loads(line)))
    if len(vs)!=140:raise ArithmeticError
    print("PASS: 140 Newton-series tests. Maximum vanishing order:",max(vs))
