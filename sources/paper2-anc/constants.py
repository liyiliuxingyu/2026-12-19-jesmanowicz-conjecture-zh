"""Rational checks on the height constants, including the optional z=8 calculation."""
from fractions import Fraction as F

def require(statement):
    if not statement:
        raise ArithmeticError("A numerical inequality failed")


def log_bounds(x):
    # ln x = 2 atanh((x-1)/(x+1)). Bound the discarded terms by a geometric series.
    x=F(x)
    require(x>=1)
    y=(x-1)/(x+1)
    N=100
    lo=2*sum(y**(2*i+1)/(2*i+1) for i in range(N))
    err=2*y**(2*N+1)/((2*N+1)*(1-y*y))
    return lo, lo+err


q=F(31,8)
upper6=log_bounds(6)[1]
budget=2*log_bounds(q)[1]+2*(q/(q-1)*log_bounds(q)[1]-log_bounds(q-1)[0])-F("4.83")
expense=upper6+max(0,upper6+budget)
require(expense < F("3.002"))
print("Upper bound on six.expense 1 in millionths:",-(-expense*10**6//1))


def valid(M,j,low):
    x,y=F(".9646"),F(".7329")
    require(M>=3 and j <= F(2,3)*F(M-1,M))
    require(x**8<F(3,4) and y**8<F(1,12))
    require(low**2<q*(1-F(1,M*M)))
    rate=(low*(x+y)-2)/(q-1)
    require(rate>j)
    print("M =",M," lower bound on upper admissible slope in millionths:",rate*10**6//1)


valid(9,F(11,24),F("1.9563"))
valid(8,F(16,35),F("1.953"))

log2,up2=log_bounds(2)
log5,up5=log_bounds(5)
require(log2>F(".693") and up2<F(".7") and log5>F("1.6"))
require(log_bounds(29)[0] > F(30,9) and log_bounds(43)[0]>F(30,8))
require(19*log5>30)


def exclude(z,c,logc,j,cost,delta):
    require(c*delta**3>1)
    require((j*z-cost)*logc > 9+F("3.002"))
    require(((j-F(1,3))*z-cost)*logc > F("3.002")+delta)


exclude(25,5,log5,F(11,24),F(5,6),F(".6"))
exclude(9,2**16,16*log2,F(11,24),F(5,6),F(".025"))
exclude(8,2**28,28*log2,F(16,35),F(5,6),F(".002"))
exclude(8,2**16,16*log2,F(16,35),F(2,3),F(".025"))

for j in (F(11,24),F(16,35)):
    require(j*30 > 9+F("3.002") and (j-F(1,3))*30>up2+F("3.002"))
print("All height constants passed.")
