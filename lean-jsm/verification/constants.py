"""Audit the explicit constants. Python 3.10+, exact rationals only.
The spectral comparison and local gain formulas are inputs, not proved by this file.
"""
from fractions import Fraction as Q
from functools import lru_cache

def check(ok):
    if not ok:
        raise ArithmeticError("constant bound failed")

@lru_cache(None)
def log_bounds(x):
    # 2*atanh(r), a positive series dominated by a geometric tail.
    x=Q(x)
    if x<1:
        lo,hi=log_bounds(1/x)
        return -hi,-lo
    r=(x-1)/(x+1)
    N=120
    a=2*sum(r**(2*k+1)/(2*k+1) for k in range(N))
    return a,a+2*r**(2*N+1)/((2*N+1)*(1-r*r))

def lo(x):
    return log_bounds(x)[0]
def hi(x):
    return log_bounds(x)[1]

def gain(j,c,d,w):
    # Equation (5.2) in the Beal preprint with an upper bound on S_j.
    c,d,w=map(Q,(c,d,w))
    t=min(Q(2),d/w)
    r=c/w
    check(0<w<=c/2 and 1<=t<=2<=r<=5)
    S=hi(Q(4,3))/4+j*hi(3)/2
    return Q(10,13)*(w*(lo(t*r)-hi(10)/2-S)+2*w-w*t/2-c/5)

s0,s1,t=map(Q,(".14150",".14246",".05377"))
d0,d1=map(Q,(".146745",".0537725"))
f0,f1=map(Q,(".12199",".05112"))
l=Q(7,78)
r=Q(10,39)
E=Q(".01060")
q=Q(".24")
# The order 7 row is applied to the shifted data at 3 when m=10.
for j,c,d,w,floor in [(0,"4.5","3.5","2.15","1.27368"),(0,"5","4","2.425","1.42467"),
                        (1,"4.5","3.5","1.53",".48395"),(0,"3.5","2.5","1.6",".96871")]:
    check(gain(j,c,d,w)>Q(floor))
    print("gain >",floor,"at",j,c,d,w)
check(Q("1.27368")>9*s0 and Q("1.42467")>10*s1 and Q(".48395")>9*t)
check(Q(".96871")+Q(1,2)>10*s1)
check(d0>s1>s0 and d1>t)
# Base losses along the long flag. Separate the common 7/78 at 3.
L=[None,t+Q(5,26),2*t,3*(t-Q(".04202")),4*(t-f1)]
check(L[1]<Q(".247") and max(L[2:])<Q(".13") and L[1]/2<Q(".13"))
check(max(L[1:])<8*Q(".04") and L[4]==E)
check(max(t+Q(11,39)-l,2*t,3*(t-f1),E)<=L[1])
check(3*(t-f1)<L[3])
# C-term at 2 in the first ordering. The first two are charged only to d.
two=[t-Q(1,26),2*t-Q(5,26),3*(t-f1)-Q(".3081"),E-Q(".3097")]
check(max(two[2:])<=-q and max(two)<=min(2*Q(".13"),8*Q(".04"))-q)
check(4*f0+Q(".3065")+16*d0-20*s1>Q(".293"))
# Zero-weight loss in the small term, also for m=1 and 2.
for m in (1,2,3,4):
    b=Q(5,13)*max(0,1-Q(m,3))
    a=max(Q(1,2),Q(3,2)-Q(m,3))
    check(5*a/13-Q(4,39)==b+l)
    check(b<=r and (m<2 or b<Q(".13")))
check(Q(4,13)>Q(".293") and 2*r>Q(".293"))
# The small-term ratios are at most 1/5 and 1/5^8, respectively.
for ratio,w,z,bound in [(Q(1,5),Q(".343"),Q("1.87"),Q(".313")),
                        (Q(1,5**8),Q(".0025"),Q("1.589"),Q(".232"))]:
    check(ratio**2<w**3)
    check(z**3>3*w*z+4-2*ratio and hi(z)/2<bound)
check(Q(1,5**8-1)<Q(".001"))
K0=Q(".313")+(Q(1,4)+l+E)*hi(3)-Q(".256040")-q*lo(2)+t*hi(Q(5,4))
K1=Q(".232")+(Q(1,4)+l)*hi(3)-Q(".256040")-Q(".293")*lo(2)+s1*Q(".001")
check(K0<Q(".288") and K1<Q(".147"))
a0=s0+t-Q(1,6)
a1=s1+t-Q(1,6)
# x=1,n>1, using d=n^(z-1).
check(9*a0>r and (r-Q(".04"))*8*lo(2)>Q(".288"))
# x>=2.
check((9*a0-Q(".13"))*11*lo(2)>Q(".288"))
check((10*a0-Q(".247"))*11*lo(2)>Q(".288"))
check((15*a0-Q(".247"))*lo(5)>Q(".288"))
# x=1,n=1.
check(9*a1-r>Q(".00965") and (9*a1-r)*23*lo(2)>Q(".147"))
check((12*a1-r)*lo(5)>Q(".147"))
print("PASS: all local rates, loss envelopes, archimedean and cutoff inequalities.")
print("Exact tight-case coefficient 9*(s1+t-1/6)-10/39 =",9*a1-r)
