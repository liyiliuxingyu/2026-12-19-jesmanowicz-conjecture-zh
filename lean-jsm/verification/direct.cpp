// Independent direct scan: g++ -O3 -std=c++17 direct.cpp -lgmp -o direct
// Only GMP integer operations are used for roots and powers.
#include <gmp.h>
#include <cstdint>
#include <iostream>
#include <cstdlib>
int main(){
    mpz_t bpow,cpow,a2,apow,c0,diff,limit;
    mpz_inits(bpow,cpow,a2,apow,c0,diff,limit,NULL);
    uint64_t count=0,trips=0;
    for(int z=2;z<=8;++z)for(int y=z+1;y<2*z;++y) {
        const unsigned long top=(z==8 && y==9)?4294967295UL:16777215UL;
        mpz_ui_pow_ui(limit,top,z);
        int hits=0;
        for(unsigned long b=1;;++b){
            mpz_ui_pow_ui(bpow,b,y);
            if(mpz_cmp(bpow,limit)>=0)break;
            ++count;
            if(mpz_root(c0,bpow,z))continue; // exact root: open interval is empty
            mpz_add_ui(c0,c0,1);
            mpz_mul(a2,c0,c0);
            mpz_set_ui(diff,b);
            mpz_submul(a2,diff,diff);
            if(!mpz_perfect_square_p(a2))continue;
            ++hits;
            ++trips;
            mpz_sqrt(a2,a2);
#ifdef PRINT_HITS
            gmp_printf("hit %Zd %lu %Zd %d %d\n",a2,b,c0,y,z);
#endif
            mpz_pow_ui(cpow,c0,z);
            mpz_sub(diff,cpow,bpow);
            for(int x=1;x<z;++x){
                mpz_pow_ui(apow,a2,x);
                if(mpz_cmp(diff,apow)==0)std::abort();
            }
        }
        std::cout<<"z="<<z<<" y="<<y<<" candidates="<<hits<<"\n"<<std::flush;
    }
    std::cout<<"PASS: "<<count<<" strict B tests, "<<trips<<" square hits.\n";
    mpz_clears(bpow,cpow,a2,apow,c0,diff,limit,NULL);
}
