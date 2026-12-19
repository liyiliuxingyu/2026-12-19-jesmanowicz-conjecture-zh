"""Remaining finite ranges in the Jesmanowicz argument. Python 3.10+, stdlib."""
from math import gcd, isqrt

def primitive(limit):
    # Euclid's parametrization, both orders of the legs.
    for i in range(2,isqrt(limit-1)+1):
        for j in range(1+i%2,i,2):
            c=i*i+j*j
            if c>=limit:
                break
            if gcd(i,j)==1:
                a,b=i*i-j*j,2*i*j
                yield a,b,c
                yield b,a,c

def x_one():
    count=0
    for a,b,c in primitive(2**23):
        count+=1
        for z in range(9,12):
            target=c**z-a
            t=b**(z+1)
            for y in range(z+1,2*z):
                if target==t:
                    raise ArithmeticError((a,b,c,1,1,y,z))
                if t>target:
                    break
                t*=b
    print("x=1, n=1, 9<=z<=11, c<2^23:",count//2,"primitive triples, both orders.")

def factors(a):
    p=2
    while a!=1:
        e=0
        while a%p==0:
            e+=1
            a//=p
        if e:
            yield p,e
        p+=1

def choices(a,x,z):
    # Every d is a product of entire prime powers in a and n^(z-x)=d^x.
    pairs=[(1,1)]
    for p,e in factors(a):
        f,r=divmod(x*e,z-x)
        if r==0:
            pairs+=[(d*p**e,n*p**f) for d,n in pairs]
    for d,n in pairs:
        if gcd(d,a//d)!=1 or n**(z-x)!=d**x:
            raise ArithmeticError
        yield a//d,n

def x_larger():
    count=cases=tests=0
    for a,b,c in primitive(2**11):
        count+=1
        for z in range(9,15):
            W=c**z
            for x in range(2,z):
                for u,n in choices(a,x,z):
                    cases+=1
                    U=u**x
                    for y in range(z+1,2*z):
                        tests+=1
                        if U+n**(y-z)*b**y==W:
                            raise ArithmeticError((a,b,c,n,x,y,z))
    print("2<=x<z, 9<=z<=14, c<2^11:",count//2,"primitive triples, both orders.")
    print(cases,"choices including exponent and common scale,",tests,"power comparisons.")

if __name__=="__main__":
    x_larger()
    x_one()
    print("PASS: all remaining ranges.")
