// C++17, signed 128-bit intermediates. Input: p n tick, ascending order.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
using I=__int128;
using Z=long long;
constexpr Z S=100000000000LL, T=100000, L=262144;
constexpr int B=256;
struct Batch{Z p,n,t;};
Z up(I a,Z b){
    assert(a>=0 && b>0 && a<I(9000000000000000000LL)*b);
    return Z((a+b-1)/b);
}
struct Knot{int j;Z a,b;};
int main(){
    vector<Batch> bs; Z p,n,t;
    while(cin>>p>>n>>t) bs.push_back({p,n,t});
    vector<Z> v{0};
    for(Z i=1;i<=B;i++)v.push_back(i);
    for(Z a=B;a<L;a*=2)for(int i=1;i<=B;i++)v.push_back(a+i*(a/B));
    const int m=int(v.size())-1;
    vector<Z> U(m+1);
    vector<vector<Knot>> ix(21,vector<Knot>(m+1));
    for(int k=2;k<=20;k++)for(int i=1;i<=m;i++){
        Z z=k*v[i];
        if(z>L)ix[k][i]={m,z-L,0};
        else{
            int j=int(lower_bound(v.begin(),v.end(),z)-v.begin());
            ix[k][i]={j,v[j]-z,v[j]-v[j-1]};
        }
    }
    Z A=0;
    reverse(bs.begin(),bs.end());
    for(auto b:bs){
        p=b.p; n=b.n; t=b.t;
        assert(p>=5 && p<=390625 && n>0 && t>=0 && t<=50000);
        Z h=p-1,f=T-t;
        int K=p>=78125?2:p>=3125?3:p>=125?6:p>=25?10:20;
        for(int rep=0;rep<n;rep++){
            for(int i=1;i<=m;i++){
                Z x=v[i],old=U[i];
                // D = sum_{k>=2} (U(kx)-U((k-1)x))/p^(k-1).
                // Finish the sum after K with the upper slope A.
                Z rest=up(I(A)*x,h);
                for(int k=K;k>=2;k--){
                    auto [j,a,b]=ix[k][i];
                    I val=U[j];
                    if(!b)val+=I(A)*a;
                    else if(a)val=(val*(b-a)+I(U[j-1])*a+b-1)/b;
                    if(k==K)rest=up(val+rest,p);
                    else rest=up(val*h+I(rest)*p,p*p);
                }
                // rest bounds (sum weights U(kx)) before subtracting U(x)/p.
                Z D=up(max(I(0),I(rest)*p-old),p);
                Z room=t*h-T*x, delta;
                if(room<=0)delta=up(I(T)*h*D-I(room)*S,h*f);
                else{
                    Z small=up(I(h)*D,h-x);
                    Z other=up(I(T)*D,f)-Z(I(room)*S/(T*(h-x)));
                    delta=max(small,other);
                }
                U[i]=up(I(old)+delta,1);
            }
            A+=up(I(T)*(A+S),f*h);
        }
        cout<<p<<" "<<n<<" "<<t<<" "<<U[1]<<" "<<A<<"\n";
    }
}
