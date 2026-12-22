// Adapted from c90_direct_bellman.cpp. Scalar unconditional price through 119993.
#include<bits/stdc++.h>
#include<omp.h>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
using U=uint64_t; using W=__uint128_t;
constexpr U S=1ULL<<56, M=1000000, D=10000000000ULL;
constexpr U W0=1ULL<<60;
constexpr int P[]={2,3,5,7,11,13,17,19,23,29,31};
struct Row{U n; int t,mask;};
vector<Row> rows;
void gen(int i,U n,int t,int m){
 if(i==11){rows.push_back({n,t,m});return;}
 for(int j=1;;j++){
  gen(i+1,n,t*j,m);
  if(n>1000000000000ULL/P[i])return;
  n*=P[i];m|=1<<i;
 }
}
U safe(W x){assert(x<=UINT64_MAX);return U(x);}
U up(W a,U b){return safe((a+b-1)/b);}
vector<int> grid,ps,ds;
vector<vector<U>> val;
vector<U> lin;
int tail,early;
U lookup(int i,int x){
 if(x>grid.back())return safe(W(lin[i])*x);
 int s=max(0,31-__builtin_clz(x)-7);
 int k=(x>>s)+128*s;
 if(x==grid[k])return val[i][k];
 U a=grid[k],b=grid[k+1];
 return up(W(val[i][k])*(b-x)+W(val[i][k+1])*(x-a),b-a);
}
struct Op{
 U p,d,den,u,tau;
 int l,e;
 Op(int i):p(ps[i]),d(U(ds[i])*(D/M)),den(M-ds[i]),l(9999/p),e(l/p){
  u=p*p;
  // Omitted values at depth >=4. Positive linear majorant with E[k|k>=5]<6.
  tau=up(up(6*lin[i+1],u),u);
 }
 U step(int x,int b,int b2,U v,U v2,U v3,U v4)const{
  assert(b<=x&&b2<=x);
  U a=up(W(x-b)*D,p)+up(W(x-b2)*D,u)+up(W(x)*D,u*(p-1));
  // depth 3 is folded; adding the whole omitted positive tail is safe.
  U y=up(W(p-1)*v2+up(W(p-1)*v3+v4,p),p);
  U delta=safe(W(tau)*x+(y>v?up(y-v,p):0));
  U bcost=up((W(delta)+(a>d?a-d:0))*M,den);

  return safe(W(v)+bcost);
 }
};
vector<Op> ops;
void init(){
 int n=ps.size();
 for(int i=0;i<256;i++)grid.push_back(i);
 for(int s=1;s<=16;s++)for(int i=128;i<256;i++)grid.push_back(i<<s);
 lin.resize(n+1);val.resize(n+1);
 val[n].resize(grid.size());
 for(int i=n-1;i>=0;i--)lin[i]=lin[i+1]+up(W(M)*(D+lin[i+1]),U(M-ds[i])*(ps[i]-1));
 assert(lin[0]<20*D);
 for(int i=0;i<n;i++)ops.emplace_back(i);
 for(int i=n-1;i>=0;i--){
  val[i].resize(grid.size());
  for(int j=1;j<int(grid.size());j++){
   int x=grid[j];
   val[i][j]=ops[i].step(x,ps[i]<10000,0,val[i+1][j],lookup(i+1,2*x),lookup(i+1,3*x),lookup(i+1,4*x));
  }
  if(i>tail)val[i+1].clear(),val[i+1].shrink_to_fit();
 }
}
constexpr int bucket[]={47,61,89,137,199,269};
constexpr int H=sizeof(bucket)/sizeof(int);
vector<int> factors;
int cap;
U solve(Row s){
 int cnt[271]={};
 for(int i=1;i<=270;i++)cnt[i]=cnt[i-1]+(s.n%i==0);
 U v[H+1][65]={};
 for(int m:factors)v[0][m]=lookup(tail,s.t*m);
 for(int i=tail-1;i>=0;i--){
  auto &o=ops[i];
  int l=o.l;
  int t=0;
  if(i<early){
   t=lower_bound(bucket,bucket+H,ps[i])-bucket+1;
   assert(t<=H);
   if(i==early-1)for(int j=1;j<=H;j++)copy_n(v[0],cap+1,v[j]);
  }
  // row 0 before first positive depth, then one row per first-prime interval
  for(int j=0;j<=t;j++){
   int b=cnt[l]+(j?cnt[l/bucket[j-1]]:0);
   for(int m:factors){
    if(i<early&&((j==0)!=(m==1)))continue;
    int x=s.t*m;
    auto y=[&](int k){return m*k<=cap?v[j?j:t][m*k]:lookup(i+1,x*k);};
    v[j][m]=o.step(x,b,cnt[o.e],v[j][m],y(2),y(3),y(4));
   }
  }
 }
 return v[0][1];
}
int main(int argc,char**argv){
 if(argc!=2)return 1;
 U L=300000000;cap=16;
 assert(1<=cap&&cap<=64);
 omp_set_num_threads(6);
 for(int m=1;m<=cap;m++){int r=m;while(r%2==0)r/=2;while(r%3==0)r/=3;if(r==1)factors.push_back(m);}

 ifstream f(argv[1]);string h;getline(f,h);int p,d;
 while(f>>p>>d){ps.push_back(p);ds.push_back(d);assert(0<=d&&d<=500000);}
 vector<bool> comp(119994);int cnt=0;
 for(int i=2;i<=119993;i++)if(!comp[i]){
  if(i>=37)assert(ps.at(cnt++)==i);
  for(int j=2*i;j<=119993;j+=i)comp[j]=true;
 }
 assert(cnt==int(ps.size()));
 tail=lower_bound(ps.begin(),ps.end(),5000)-ps.begin();
 early=lower_bound(ps.begin(),ps.end(),271)-ps.begin();
 init();
 gen(0,1,1,0);
 U z=W0,Z=W0,mass=W0;
 for(int q:P){z=U(W(z)*(q-1)/q);Z=up(W(Z)*(q-1),q);mass=up(W(mass)*q,q-1);}
 vector<U> results(rows.size());
 #pragma omp parallel for schedule(dynamic,64)
 for(int i=0;i<(int)rows.size();i++){
  auto s=rows[i];
  assert(s.t<=100000);
  results[i]=s.n<=L?solve(s):lookup(0,s.t);
 }
 U ans=0;
 for(int i=0;i<(int)rows.size();i++){
  auto s=rows[i];

  U v=Z;
  ans=safe(W(ans)+safe((W(v)*results[i]+W(s.n)*D-1)/(W(s.n)*D)));
  U a=U(W(z)*s.t/s.n);assert(mass>=a);mass-=a;
 }
 U rem=up(W(mass)*lin[0],D);
 U result=safe(W(ans)+rem);
 cout<<"finite "<<result<<" / 2^60"<<endl;
 assert(result==1044852317186925592ULL);
}
