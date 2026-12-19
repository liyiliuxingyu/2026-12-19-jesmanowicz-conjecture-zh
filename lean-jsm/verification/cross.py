"""Independent loop over c,a,d, allowing all d | a. No primitive parametrization."""
from math import isqrt
def main():
    count=cases=0
    for c in range(5,2048):
        for a in range(1,c):
            r=c*c-a*a
            b=isqrt(r)
            if b*b!=r:
                continue
            count+=1
            for d in range(1,a+1):
                if a%d:
                    continue
                u=a//d
                for z in range(9,15):
                    for x in range(2,z):
                        delta=c**z-u**x
                        for h in range(1,z):
                            cases+=1
                            v,rem=divmod(delta,b**(z+h))
                            if not v:
                                break
                            # Necessary after eliminating n, whether or not a root exists.
                            if rem==0 and v**(z-x)==d**(x*h):
                                raise ArithmeticError((a,b,c,d,x,z+h,z))
    print(count,"ordered triples (all, even nonprimitive),",cases,"tests.")
    print("PASS: 2<=x<z, 9<=z<=14, c<2^11.")
if __name__=="__main__":
    main()
