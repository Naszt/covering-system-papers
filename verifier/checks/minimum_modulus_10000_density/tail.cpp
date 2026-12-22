// Based on c90_tilted_tail.cpp. Unconditional first-moment law and cubic tail.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
using W=__uint128_t;
constexpr int M=1000000;
constexpr U S=1ULL<<56;
U up(W a,U b){W v=a/b+(a%b!=0);assert(v<=UINT64_MAX);return U(v);}
U mul(U a,U b){return up(W(a)*b,S);}
U add(U a,U b){assert(a<=UINT64_MAX-b);return a+b;}
vector<int> grid,ps,ds;
using Law=vector<U>;
int G,bin;
int id(int x){
 if(x>=grid.back())return G;
 if(x<2*bin)return x-1;
 int k=31-__builtin_clz(x)-__builtin_ctz(bin);
 return bin*k+(x>>k)-1;
}
void push(Law &v,int x,U mass){
 if(!mass)return;
 int j=id(x);
 if(x==grid[j]||j==G){v[j]=add(v[j],mass);return;}
 assert(grid[j]<x&&x<grid[j+1]);
 // Ordinary probability chord, converted to first-moment weights.
 U b=grid[j+1],a=grid[j];
 U den=U(x)*(b-a);
 v[j]=add(v[j],up(W(mass)*a*(b-x),den));
 v[j+1]=add(v[j+1],up(W(mass)*b*(x-a),den));
}
U mass(const Law& a){U t=0;for(auto z:a)t=add(t,z);return t;}
Law axis(const Law& v,int p,int d,bool only_positive,int end){
 U den=M-d;
 U cp=up(W(S)*M,den*p);
 U zero=only_positive?0:S-U(W(S)*M/(den*p));
 Law b(G+1);
 for(int j=0;j<=G;j++)b[j]=mul(zero,v[j]);
 for(int k=2;k<=end;k++){
  U w=up(W(cp)*(p-1)*k,p);
  for(int j=0;j<=G;j++)if(v[j]){
   U x=U(grid[j])*k;
   push(b,min<U>(grid.back(),x),mul(v[j],w));
  }
  cp=up(cp,p);
 }
 // sum_{k>end} k P(D=k) = c p^{-end} (end+1 + 1/(p-1)).
 b[G]=add(b[G],mul(mass(v),cp*(end+2)));
 return b;
}
Law initial(){
 Law w(2048,S);

 Law ans(G+1);
 function<void(int,int,const Law&)> rec=[&](int i,int m,const Law& a){
  if(i==11){
   for(int j=0;j<=G;j++)ans[j]=add(ans[j],mul(a[j],w[m]));
   return;
  }
  int p=ps[i];
  Law b=a;
  for(U &v:b)v=up(W(v)*(p-1),p);
  rec(i+1,m,b);
  rec(i+1,m|(1<<i),axis(a,p,0,true,60));
 };
 Law a(G+1);a[0]=S;rec(0,0,a);
 return ans;
}
U bill(const Law& v,int p,int d){
 U t=v[G];
 for(int j=G-1;j>=0;j--){
  U x=U(M)*grid[j],b=U(d)*(p-1);
  if(x<=b)break;
  t=add(t,up(W(v[j])*(x-b),x));
 }
 return t;
}
int main(int argc,char**argv){
 assert(argc==2);
 bin=128;assert(bin>0&&bin<=1024&&(bin&(bin-1))==0);
 int speed=500;assert(speed>0);
 for(int x=1;x<=1<<27;x+=max(1,1<<max(0,31-__builtin_clz(x)-__builtin_ctz(bin))))grid.push_back(x);
 G=grid.size()-1;
 for(int j=0;j<=G;j++)assert(id(grid[j])==j);
 const int R=100000000;
 vector<bool> c(R+1);
 for(int i=2;i<=R;i++)if(!c[i]){
  ps.push_back(i);
  if(i<=10000)for(int j=i*i;j<=R;j+=i)c[j]=true;
 }
 assert(ps.size()==5761455&&ps[664578]==9999991);
 Law a=initial();
 ifstream in(argv[1]);string header;getline(in,header);
 int p,d,i=11;
 while(in>>p>>d){
  assert(ps[i++]==p&&d>=0&&d<=500000);
  a=axis(a,p,d,false,12);
 }
 assert(i==11301);
 cout<<"initial weighted first moment "<<setprecision(14)<<double(mass(a))/S<<endl;
 W m3=1ULL<<8;
 ifstream fin(argv[1]);getline(fin,header);int pp=0;
 for(int q:ps){
    int dd=0;
    if(q>=37&&q<=119993){fin>>pp>>dd;assert(pp==q);}
    if(q>119993)dd=q<10000000?440000:500000;
    W num=W(M)*(7*W(q)*q-2*q+1);
    W den=W(M-dd)*(q-1)*(q-1)*(q-1);
    assert(m3<(W(1)<<64));
    assert(num<=(W(-1)-den)/(W(1)<<48));
    W coef=((num<<48)+den-1)/den;
    assert(coef<(W(1)<<66)&&m3<=(W(-1)-(W(1)<<48))/coef);
    m3+=(m3*coef+(W(1)<<48)-1)>>48;
 }
 assert(m3<(W(1)<<64));
 cout<<"third8 "<<U(m3)<<endl;
 assert(m3==357421770719183ULL);
 U total=0;
 while(i<int(ps.size())){
  p=ps[i];d=p<10000000?440000:500000;
  U z[5]={S,0,0,0,0},over=0,charge=0;
  int lim=min(p+p/speed,p<10000000?10000000:R);
  do{
   int q=ps[i++];
   U den=U(M-d)*q;
   charge=add(charge,up(W(S)*M,U(M-d)*(q-1)));
   U one=up(W(S)*M,den),b0=S-U(W(S)*M/den);
   U b1=up(W(one)*2*(q-1),q);
   U b2=up(W(one)*3,q)+up(W(one)*4,U(q)*q);
   U rem=up(up(up(6*one,q),q),q);
   U sm=0;for(U v:z)sm=add(sm,v);
   over=add(add(mul(over,add(add(b0,b1),add(b2,rem))),mul(sm,rem)),
            add(mul(z[4],b1),mul(add(z[3],z[4]),b2)));
   for(int j=4;j>=0;j--)
    z[j]=add(mul(z[j],b0),add(j?mul(z[j-1],b1):0,j>=2?mul(z[j-2],b2):0));
  }while(i<int(ps.size())&&ps[i]<=lim);
  Law b(G+1);
  for(int j=0;j<=G;j++)if(a[j])
   for(int k=0;k<=4;k++){
    int dest=id(min<U>(grid.back(),U(grid[j])<<k));
    b[dest]=add(b[dest],mul(a[j],z[k]));
   }
  b[G]=add(b[G],mul(mass(a),over));
  a.swap(b);
  total=add(total,mul(charge,bill(a,p,d)));
  if(i==int(ps.size()))assert(total==2727973991011344ULL/16);
  if(i==664579||i==int(ps.size()))
   cout<<i<<" charge / 2^60 "<<16*total<<" decimal "<<double(total)/S<<" overflow "<<double(a[G])/S<<endl;
 }
}
