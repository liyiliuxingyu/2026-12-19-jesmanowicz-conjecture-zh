"""Independent audit of the dihedral inputs. Python 3.10+, python-flint 0.9.
All breakpoints are exact rationals. Bounds for transcendental functions use
Arb ball arithmetic. There are no imports from the previous verification scripts.
"""
from fractions import Fraction as F
from itertools import combinations
from flint import arb, ctx
ctx.prec=192

def a(x):
    if isinstance(x,arb):
        return x
    x=F(x)
    return arb(x.numerator)/x.denominator

def log(x):
    return a(x).log()

def above(label,bound,threshold):
    if not bound>a(threshold):
        raise ArithmeticError((label,bound,threshold))
    print("%-28s  %s   margin %s"%(label,bound.str(18), (bound-a(threshold)).str(9)))

def same(x,y):
    if not (abs(x-y)<a(F(1,10**46))):
        raise ArithmeticError((x,y))

def mass(lo,hi):
    return 1/F(lo)-1/F(hi)

# Integrate the minimum of rational affine functions against du/u^2.
def lower(lines,lo,hi):
    pts={F(lo),F(hi)}
    for (m,n),(r,s) in combinations(lines,2):
        if m!=r:
            t=F(s-n,m-r)
            if lo<t<hi:
                pts.add(t)
    pts=sorted(pts)
    out=arb(0)
    for u,v in zip(pts,pts[1:]):
        slope,offset=min(lines,key=lambda pair:pair[0]*(u+v)/2+pair[1])
        out+=a(slope)*log(v/u)+a(offset*mass(u,v))
    return out

def I2(c,d,w):
    return [(w,0),(0,d),(-w,2*c)]

def I1(c,w):
    return [(w/2,0),(-w/2,c)]

def pair(q,c,d,w):
    q=F(q)
    return [(w/2,c/q),(w/2,d+1/q),(3*w/2,2/q),(-w/2,d+(c+1)/q)]

R=2*mass(1,2)+mass(2,5)
S=[(log(2)-log(3)/2)/2,(log(2)+log(3)/2)/2]

def isolated(j,c,d,w):
    c,d,w=map(F,(c,d,w))
    if not 0<=w<=c/2 or d>c:
        raise ArithmeticError
    return (lower(I2(c,d,w),1,2)+lower(I1(c,w),2,5)-a(w)*S[j])/a(R)

def two(j,m,w,extra=0):
    c=1+F(m,2)
    w=F(w)
    if not 0<=w<=c/2:
        raise ArithmeticError
    # u and 2u paired. At 4u, use I1 in its own frequency variable.
    return (lower(pair(2,c,c-2,w),1,2)+lower(I1(c,w),4,5)+
            a(extra*mass(1,F(5,4)))-a(w)*S[j])/a(R)

def three(c,d):
    c,d=map(F,(c,d))
    return (lower(pair(3,c,d,F(0)),1,F(5,3))+
            lower(I2(c,d,F(0)),F(5,3),2))/a(R)

def fee():
    # Reconstruct the constant from the two reciprocal intervals of the profile.
    gamma=arb.const_euler()+(2*arb.pi()).log()
    def H(t):
        return a(t)*log(t) if t else a(0)
    intervals=[(F(1,5),F(1,2),1),(F(1,2),F(1),2)]
    c=d=a(0)
    for l,h,b in intervals:
        c+=a(F(b*b,2))*(H(h)-H(l)-H(h-l)-a(h-l)*gamma)
        for L,U,k in intervals:
            if h<=L:
                c-=a(F(b*k,2))*(H(U-l)-H(L-l)-H(U-h)+H(L-h))
            d+=a(F(b*k,4))*(H(h+U)-H(h+L)-H(l+U)+H(l+L))
    scalar=a(mass(1,2)+F(3,4)*mass(1,F(5,4)))*log(2)+a(F(2,3)*mass(1,F(5,3)))*log(3)
    phi=(c+d+scalar)/a(2*R)
    same(phi,(132*log(2)-137*log(3)+90*log(5)+21*log(7)-69*gamma)/156)
    above("minus fee",-phi,".256040")
    return phi

def main():
    fee()
    for label,j,c,d,w,threshold in [
            ("short 9",0,"4.5","3.5","2.15","1.27368"),
            ("short 10",0,5,4,"2.425","1.42467"),
            ("long 9",1,"4.5","3.5","1.53",".48395"),
            ("short at 3, m=10",0,"3.5","2.5","1.6",".96871"),
            ("increment 0",0,1,1,".5",".29349"),
            ("increment 1",1,1,1,".34",".107545"),
            ("old long 3",1,"1.5",".5",".36",".12606"),
            ("old long 4",1,2,1,".58",".20448")]:
        above(label,isolated(j,c,d,w),threshold)
    # Both of the original order-four tests are recomputed from the four lines of J.
    above("2, short m=4",two(0,4,".875"),".79446")
    above("2, long m=4",two(1,4,".5"),F(".3097")+4*F(".05112"))
    above("2, short m=20 saving",two(0,4,".875")+8*isolated(0,1,1,".5")-20*a(".14246"),".293")
    thirty=two(0,30,8)
    same(thirty,(a(F(111,20))+4*log(F(841,640))-8*S[0])/a(R))
    above("2, short m=30",thirty,"4.6669")
    above("2, short m=30 saving",thirty-30*a(".14246"),".393")
    # Old extra gain at the third slot from (4.15). It is unnecessary in the new derivation.
    same(two(1,1,0,F(1,4)),a(F(1,26)))
    same(two(1,2,0),a(F(5,26)))
    above("2, long m=3 original",two(1,3,0,F(1,2)),F(".3081")+3*F(".05112"))
    same(two(1,1,0),a(0))
    same(two(1,3,0),a(F(5,13)))
    same(a(F(1,3))+(lower(pair(2,0,F(-2,3),F(0)),1,2)+a(F(1,20)))/a(R),a(F(4,13)))
    for m in range(1,5):
        D=max(F(1,2),F(3,2)-F(m,3))
        same(three(0,-D),-a(F(7,78)+F(5,13)*max(0,1-F(m,3))))
    same(three(0,-1),-a(F(11,39)))
    same(three(0,F(-1,2)),-a(F(7,78)))
    for m in (3,4):
        same(three(F(m-1,2),F(m-3,2)),a(F(2*(m-1),39)))
    above("3, shifted short surplus",isolated(0,"3.5","2.5","1.6")+a(".5")-10*a(".14246"),0)
    # For Z>1 the cubic in the paper has increasing left-minus-right.
    for r,z,f in [(F(1,5),F("1.760"),F(".287")),(F(1,5**8),F("1.589"),F(".232"))]:
        above("cubic test",a(z**3-4+2*r)-3*a(z)*a(r*r).root(3),0)
        above("archimedean slack",a(f)-log(z)/2,0)
    def constant(rd,credit,err,correction):
        return a(rd)+(a(F(1,4)+F(7,78))+a(err))*log(3)-a(".256040")-a(credit)*log(2)+correction
    K=constant(".313",".24",".0106",a(".05377")*log(F(5,4)))
    H=constant(".287",".20",0,a(".05377")/4)
    V=constant(".232",".293",0,a(".14246")/1000)
    above("original slack",a(".288")-K,0)
    above("revised slack",a(".280")-H,0)
    above("swapped slack",a(".147")-V,0)
    above("z=9, extra saving",a(".077")-constant(".232",".393",0,a(".14246")/1000),0)
    above("z=9, cutoff",12*log(2)*a(F(37673,3900000))-a(".147")+a(".1")*log(2),0)
    print("PASS: all local, scalar contact and archimedean tests.")
if __name__=="__main__":
    main()
