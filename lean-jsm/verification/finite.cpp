// g++ -O3 -std=c++17 finite.cpp -o finite
// Exact finite part of the exclusion for 2 <= z <= 8.
// All floating point estimates are checked and corrected with integer tests.
#include <array>
#include <cstdlib>
#include <cstdint>
#include <cmath>
#include <iostream>
#include <algorithm>
using namespace std;
using U=uint64_t;
constexpr U ONE=1;
struct Big {
    array<uint32_t,16> limb{};
    int n=1;
    Big(U base,int e) {
        if(base>=(ONE<<32)||e>15) abort();
        limb[0]=1;
        while(e-->0){
            U carry=0;
            for(int i=0;i<n;i++) {
                carry+=base*limb[i];limb[i]=uint32_t(carry);carry>>=32;
            }
            if(carry){
                if(n>=16)abort();
                limb[n++]=uint32_t(carry);
            }
        }
    }
    bool operator< (const Big& b)const {
        if(n!=b.n)return n<b.n;
        for(int i=n-1;i>=0;--i) if(limb[i]!=b.limb[i])return limb[i]<b.limb[i];
        return false;
    }
};
U root(U b,int y,int z,U lim) {
    // min(lim-1, floor(b^(y/z))). Called only for b>0.
    Big lhs(b,y);
    U a=min(lim-1,U(pow(double(b),double(y)/z)));
    while(lhs<Big(a,z))--a;
    while(a<lim-1 && !(lhs<Big(a+1,z)))++a;
    return a;
}
constexpr int M=64*9*5*7*11;
bool squares[M];
U checked=0, blocks=0, tri=0;
U modpow(U a,int e){U r=1;while(e-->0)r*=a;return r;}
void test(U b,U c,int y,int z) {
    if(c<=b) return;
    U diff=c*c-b*b;
    if(!squares[diff%M])return;
    U a=U(sqrt(double(diff)));
    if(a>=(ONE<<32))a=(ONE<<32)-1;
    while(a*a>diff)--a;
    while(a+1<(ONE<<32) && (a+1)*(a+1)<=diff)++a;
    if(a*a!=diff)return;
    ++tri;
#ifdef PRINT_HITS
    cout << "hit " << a << ' ' << b << ' ' << c << ' ' << y << ' ' << z << '\n';
#endif
    U delta=modpow(c,z)-modpow(b,y), t=1;
    for(int x=1;x<z;++x) {
        t*=a;
        // Unsigned overflow gives reduction modulo 2^64.
        if(t==delta){
            // Check this residue match exactly, using carry arithmetic.
            auto sum=Big(a,x),bb=Big(b,y),goal=Big(c,z);
            U carry=0;
            for(int i=0;i<16;++i){
                carry+=U(sum.limb[i])+bb.limb[i];
                sum.limb[i]=uint32_t(carry);carry>>=32;
            }
            if(carry)abort();
            if(sum.limb==goal.limb){
                cerr<<"exception "<<a<<" "<<b<<" "<<c<<" "<<x<<" "<<y<<" "<<z<<"\n";
                abort();
            }
        }
    }
}
void scan(int z,int y) {
    U lim=ONE<<((z==8&&y==9)?32:24);
    U stop=root(lim-1,z,y,lim);
    U stride=ONE<<((8*(2*z-y))/z);
    U start=checked, before=tri;
    for(U b=1;b<=min(stop,ONE<<16);b++){
        U c=root(b,y,z,lim)+1;
        if(c<lim)test(b,c,y,z);
        ++checked;
    }
    if(stop>(ONE<<16)){
        U L=ONE<<16, lo=root(L,y,z,lim);
        while(L<stop) {
            U R=min(L+stride,stop),hi=root(R,y,z,lim);
            ++blocks;
            for(U b=L+1;b<=R;++b){
                U floor_line=lo+((hi-lo)*(b-L))/(R-L);
                for(U c=floor_line;c<=floor_line+2&&c<lim;++c)test(b,c,y,z);
                ++checked;
            }
            L=R;lo=hi;
        }
    }
    if(checked-start!=stop)abort();
    cout<<"z="<<z<<" y="<<y<<" B_count="<<stop<<" square_hits="<<tri-before<<"\n"<<flush;
}
int main() {
    for(U i=0;i<M;++i)squares[(i*i)%M]=true;
    for(int z=2;z<=8;z++)for(int y=z+1;y<2*z;y++)scan(z,y);
    cout<<"PASS B_count="<<checked<<" chord_blocks="<<blocks<<" square_hits="<<tri<<"\n";
}
