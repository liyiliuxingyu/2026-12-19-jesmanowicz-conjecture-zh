"""Check the numerical specialization to the dihedral cover (Python 3.10+).
No external libraries. All comparisons use rational endpoints. The output
decimals are for display only. No previously tabulated gains are imported.
The local coefficient calculus and the spectral theorem are mathematical
inputs. This program checks their numerical application, not those theorems.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


class Bounds:
    def __init__(self, lo, hi=None):
        self.lo = Q(lo)
        self.hi = Q(hi) if hi is not None else self.lo
        assert self.lo <= self.hi

    @staticmethod
    def of(x):
        return x if isinstance(x, Bounds) else Bounds(x)

    def __add__(self, other):
        y = self.of(other)
        return Bounds(self.lo+y.lo, self.hi+y.hi)

    __radd__ = __add__

    def __neg__(self):
        return Bounds(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-self.of(other))

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, k):
        k = Q(k)
        a, b = k*self.lo, k*self.hi
        return Bounds(min(a,b), max(a,b))

    __rmul__ = __mul__

    def __truediv__(self,k):
        return self * (1/Q(k))

    def exact(self, r):
        assert self.lo == self.hi == Q(r), (self.lo,self.hi,r)

    def show(self, what):
        # Outward rounding at 12 decimal places.
        scale = 10**12
        def render(n):
            return ("-" if n < 0 else "") + f"{abs(n)//scale}.{abs(n)%scale:012d}"
        print(what, "["+render(self.lo*scale//1)+", "+render(-((-self.hi*scale)//1))+"]")


@lru_cache(None)
def short_log(r):
    assert 1 <= r <= 2
    x = (r-1)/(r+1)
    n = 36
    s = 2*sum(x**j/j for j in range(1,2*n,2))
    err = 2*x**(2*n+1)/((2*n+1)*(1-x*x))
    return Bounds(s, s+err)


@lru_cache(None)
def log(r):
    r = Q(r)
    assert r > 0
    k = r.numerator.bit_length()-r.denominator.bit_length()
    u = r / Q(2)**k
    if u < 1:
        u *= 2
        k -= 1
    t = short_log(u) + k*short_log(Q(2))
    d = 10**24
    return Bounds(Q(t.lo*d//1,d),Q(-((-t.hi*d)//1),d))


def atan_inv(k):
    x = Q(1,k)
    s = sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(18))
    return Bounds(s,s+x**37/37)


def charge():
    # Reciprocal intervals [l,h], order b. Compute the scalar contacts by
    # intersecting pairs of intervals at every possible prime-power shift.
    blocks = [(Q(1,5),Q(1,2),1),(Q(1,2),Q(1),2)]
    mass = sum((h-l)*b for l,h,b in blocks)
    assert mass == Q(13,10)
    c = {}
    for p in (2,3,5):
        q, c[p] = p, Q(0)
        while q <= 5:
            for (l,h,b),(L,H,B) in product(blocks,repeat=2):
                c[p] += b*B*max(0,min(h,H/q)-max(l,L/q))
            q *= p
    assert c == {2: Q(13,20), 3: Q(4,15), 5: 0}
    print("Scalar contacts divided by log(p):",c)
    pi = 16*atan_inv(5) - 4*atan_inv(239)
    # Euler-Maclaurin with the first omitted term.
    n = 128
    gamma = (sum(Q(1,j) for j in range(1,n+1)) - log(n) - Q(1,2*n)
             + Q(1,12*n*n) - Q(1,120*n**4) + Bounds(0,Q(1,252*n**6)))
    G = gamma + Bounds(log(2*pi.lo).lo,log(2*pi.hi).hi)
    def F(t):
        return t*log(t) if t else Bounds(0)
    C = sum((F(h)-F(l)-F(h-l)-(h-l)*G)*Q(b*b,2) for l,h,b in blocks)
    for (l,h,b),(L,H,B) in combinations(blocks,2):
        C -= Q(b*B,2)*(F(H-l)-F(L-l)-F(H-h)+F(L-h))
    D = sum(Q(b*B,4)*(F(h+H)-F(h+L)-F(l+H)+F(l+L))
            for (l,h,b),(L,H,B) in product(blocks,repeat=2))
    phi = (C + D + sum(c[p]*log(p) for p in c))/(2*mass)
    phi.show("Dihedral constant")
    assert phi.hi < Q("-.256040")
    # A second check of the symbolic collection of terms.
    diff = 156*phi-(132*log(2)-137*log(3)+90*log(5)+21*log(7)-69*G)
    assert diff.lo <= 0 <= diff.hi and diff.hi-diff.lo < Q(1,10**10)


def integral(lines, a, b):
    # In reciprocal frequency t, a slot contributes min(A+B/t) dt.
    # Work out each linear piece by testing where it is below every other
    # candidate. There is no list of supplied breakpoints.
    lines = sorted(set(lines))
    total, length = Bounds(0), Q(0)
    for A,B in lines:
        lo,hi = Q(a),Q(b)
        for C,D in lines:
            if A<C:
                lo = max(lo,(D-B)/(A-C))
            elif A>C:
                hi = min(hi,(D-B)/(A-C))
            elif B>D:
                lo = hi
                break
        if lo<hi:
            length += hi-lo
            total += A*(hi-lo) + B*log(hi/lo)
    assert length == b-a
    return total


def gain(j,e,f,w,p=0):
    e,f,w = map(Q,(e,f,w))
    assert j in (0,1) and p in (0,2,3) and e>=0 and f<=e and 0<=2*w<=e
    S = log(Q(4,3))/4 + j*log(3)/2
    single = [(0,w/2),(e,-w/2)]
    double = [(0,w),(f,0),(2*e,-w)]
    if not p:
        area = integral(single,Q(1,5),Q(1,2))+integral(double,Q(1,2),1)
    else:
        paired = [(e/p,w/2),(f+Q(1,p),w/2),(Q(2,p),3*w/2),
                  (f+(e+1)/p,-w/2)]
        lo = max(Q(1,2),Q(p,5))
        area = integral(paired,lo,1)
        # Remove the two paired intervals. Integrate everything else in
        # its own frequency, in particular the slot at 4u for p=2.
        area += integral(double,Q(1,2),lo)
        area += integral(single,Q(1,5),lo/p)
        area += integral(single,Q(1,p),Q(1,2))
    return (area-S*w)*Q(10,13)


def local():
    s0,s1,t = Q(".14150"),Q(".14246"),Q(".05377")
    ell = Q(7,78)
    for j,e,f,w,bound in [(0,"4.5","3.5","2.15","1.27368"),
                           (0,5,4,"2.425","1.42467"),
                           (1,"4.5","3.5","1.53",".48395"),
                           (0,"3.5","2.5","1.60",".96871")]:
        g = gain(j,e,f,w)
        g.show(f"Isolated j={j} e={e}")
        assert g.lo>Q(bound)
    assert Q("1.27368")>9*s0 and Q("1.42467")>10*s1
    assert Q(".48395")>9*t and Q(".48395")+ell>10*t
    assert Q(".96871")+Q(1,2)>10*s1
    inc0 = gain(0,1,1,".5")/2
    inc1 = gain(1,1,1,".34")/2
    inc0.show("Short increment per order")
    inc1.show("Long increment per order")
    assert inc0.lo > Q(".146745") > s1 > s0
    assert inc1.lo > Q(".0537725") > t
    g4 = gain(0,3,1,".875",2)
    g30 = gain(0,16,14,8,2)
    assert g4.lo>Q(".79446") and g30.lo>Q("4.6669")
    for m,g,threshold in [(20,g4+16*inc0,".293"),(30,g30,".393")]:
        (g-m*s1).show(f"Short 2-adic surplus at order {m}")
        assert (g-m*s1).lo>Q(threshold)
    # The inequalities for the entire rays follow by the increment lemma.
    for p,seeds in [
        (0,[(Q(1,2),Q(-1,2),Q(-5,26)),(1,0,0)]),
        (2,[(Q(3,2),Q(-1,2),0),(2,0,Q(5,26)),(Q(5,2),Q(1,2),Q(5,13))]),
        (3,[(0,-1,Q(-11,39)),(0,Q(-1,2),-ell),(1,0,Q(4,39))])]:
        for m,(e,f,seed) in enumerate(seeds,1):
            gain(1,e,f,0,p).exact(seed)
            cap = Q(".054") if p==2 else Q(".247" if m==1 else ".13")
            assert t*m-seed<=cap+(ell if p==3 else 0)
        print(f"Long flag p={p or '>3'}:",[str(v[2]) for v in seeds])
    assert 3*t-Q(5,13)<-Q(".20")
    for m in (1,2,3,4):
        loss = Q(5,13)*max(0,1-Q(m,3))
        gain(0,0,min(0,Q(m,3)-1),0).exact(-loss)
        gain(0,0,-max(Q(1,2),Q(3,2)-Q(m,3)),0,3).exact(-ell-loss)
    gain(0,0,0,0,2).exact(0)
    (gain(0,0,Q(-2,3),0,2)+Q(1,3)).exact(Q(7,26))
    print("Unmeasured term: odd losses and even m >= 2 checked.")


def global_bounds():
    for beta,h,v,limit in [(Q(1,2),".79371","1.87",".313"),
                            (Q(1,5),".59","1.76",".287"),
                            (Q(1,5**8),".05","1.589",".232")]:
        h,v = Q(h),Q(v)
        assert beta<h**3 and 0<h<v and v**3>3*h*h*v+4-2*h**3
        assert log(v).hi/2<Q(limit)
    s0,s1,t = Q(".14150"),Q(".14246"),Q(".05377")
    d0,d1 = s0+t-Q(1,6),s1+t-Q(1,6)
    r = Q(10,39)
    fee = (Q(1,4)+Q(7,78))*log(3)-Q(".256040")
    rev = Q(".313")+fee+(t-Q(".20"))*log(2)
    ordinary = Q(".287")+fee-Q(".20")*log(2)+t/4
    swap = Q(".232")+fee-Q(".293")*log(2)+s1/1000
    assert (9*d0*log(5)).lo>Q(".414") and rev.hi<Q(".329")
    assert ordinary.hi<Q(".280") and swap.hi<Q(".147")
    for name,value in (("Reverse",rev),("Ordinary",ordinary),("Exchanged",swap)):
        value.show(name+" upper bound")
    assert 9*d0-r==Q(3977,3900000) and 9*d1-r==Q(37673,3900000)
    assert (Q(".147")-(Q(".51")-Q(".293"))*log(2)).hi<0
    gap = (9*d1-r)*log(4096) - (Q(".147")-log(2)/10)
    assert gap.lo>0
    gap.show("Final cutoff margin")


if __name__ == "__main__":
    charge()
    local()
    global_bounds()
    print("PASS: reciprocal-frequency integrations and height bounds.")
