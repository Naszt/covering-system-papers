// Independent fixed-point replay for F9, degrees 2 through 6.
// Compile with g++ -O3 -std=c++17 -ftrapv (assertions enabled).
// Input from f9_root_overlap.py. All scaled costs are rounded UP.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Enable assertions for the verifier
#endif

using I = __int128_t;
constexpr I unit = 10000000000000000LL;
constexpr I factor = 1000000, poly = unit * factor;
constexpr int top = 262144;
constexpr long long base = 1000000;

I up(I a, long long b) {
    assert(a >= 0 && b > 0);
    return (a+b-1)/b;
}
std::string show(I x) {
    assert(x>=0);
    return x<10 ? std::to_string(int(x)) : show(x/10)+char('0'+int(x%10));
}
int main() {
    std::vector<int> nodes;
    std::vector<int> at(top+1, -1);
    for(int n=1; n<=top; ++n) {
        int rest=n;
        for(int d : {2,3,5,7}) while(rest%d==0) rest/=d;
        if(rest==1) { at[n]=int(nodes.size()); nodes.push_back(n); }
    }
    int size=int(nodes.size());
    assert(size==905);
    std::vector<I> h(size), next(size);
    std::vector<std::array<int,11>> link(size);
    for(int i=0; i<size; ++i) {
        I v=nodes[i];
        // 2.50e-9 v^4/top^2 and 5.59e-8 v^2 are for the SAME schedule.
        h[i]=up(25000000*v*v*v*v,1LL*top*top);
        for(int f=2; f<=10; ++f)
            link[i][f]=(v*f<=top ? at[int(v*f)] : -1);
    }
    I A=0, B=559*poly/10000000000LL;
    for(int row=0; row<102144; ++row) {
        long long p,num;
        if(!(std::cin>>p>>num)) return 2;
        assert(p>=81 && p<=531441 && num>=0 && num<=490000);
        long long b=base-num, r=p-2;
        // Invariants bound all signed intermediates well below 2^127.
        assert(A<=100*poly && B<=poly/100);
        for(int i=0; i<size; ++i) {
            I v=nodes[i], square=v*v;
            // For D positive with P(D=d)=(p-1)/p^d, conditional on D>=10
            // the multiplier 1+D has mean <=12 and second moment <=145.
            I mean=up(A*v*12+B*square*145,factor);
            for(int f=10; f>=2; --f) {
                int pos=link[i][f];
                I cost=pos>=0 ? h[pos] : up(A*v*f+B*square*f*f,factor);
                mean=up((p-1)*cost+mean,p);
            }
            // Kernel expectation is h + rho * (p-1)/(p*(p-2)) * (mean-h).
            I slope=up((p-1)*std::max(I(0),mean-h[i]),p*r);
            I gap=base*(v-1)-num*r;
            I large=up(base*slope,b);
            if(gap>=0) {
                next[i]=h[i]+large+up(unit*gap,b*r);
            } else {
                long long z=r-int(v)+1;
                I small=up(r*slope,z);
                // (c-kappa)/c = -gap/(base*z). Round the deduction down.
                next[i]=h[i]+std::max(small,large-((-gap)*unit)/(base*z));
            }
            assert(next[i]>=0 && next[i]<=unit*10000000000LL);
        }
        A+=up((poly+A)*base,b*r);
        B+=up(B*base*(3*p-1),b*(p-1)*r);
        h.swap(next);
    }
    std::cout<<show(A)<<' '<<show(B)<<'\n';
    for(int i=0; i<size; ++i) std::cout<<nodes[i]<<' '<<show(h[i])<<'\n';
}
