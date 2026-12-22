// Integer lower certificate for credit on missing rows. Prices in thousandths.
#include<bits/stdc++.h>
#include<omp.h>
using namespace std;
#ifdef NDEBUG
#error assertions required
#endif
using U=uint64_t;using W=__uint128_t;using I=int64_t;
const int P[]={2,3,5,7,11,13,17,19,23,29,31};
constexpr int R=5,B=6,NB=R+B,M=1000000,A=1000,G=24,HZ=48;
constexpr U S=1000000000000000ULL,T=1000000000000ULL;
int L,H,lastP;
struct Root{int x,t;U prob;};
vector<Root> ls,hs;
void roots(int i,int x,int t,int last){
 if(i==11){
  if(x<=L)ls.push_back({x,t,0});
  if(x<=H){
    U w=T/x;
    for(int j=0;j<11;j++)if(j<last||x<=H/P[j])w=w*(P[j]-1)/P[j];
    hs.push_back({x,t,w});
  }
  return;
 }
 for(int e=0;;e++){
    roots(i+1,x,t*(e+1),e?i:last);
    if(x>max(L,H)/P[i])return;
    x*=P[i];
 }
}
int choose[NB+1][NB+1];
struct Bin{
 int p,d,cut,lim;
 U law[R+1][B+1],cost[R+1][HZ+1];
};
vector<Bin> bins;
int early;
U prices[HZ+1];

void setup(string file){
 ifstream f(file);string head;getline(f,head);int p,d;
 vector<pair<int,int>> tab;
 while(f>>p>>d){assert(d>=0&&d<=500000);if(p<=lastP)tab.push_back({p,d});}
 assert(tab.size()&&tab[0].first==37);
 vector<bool> composite(lastP+1);int np=0;
 for(int q=2;q<=lastP;q++)if(!composite[q]){
  if(q>=37)assert(tab.at(np++).first==q);
  if(q<=lastP/q)for(int j=q*q;j<=lastP;j+=q)composite[j]=true;
 }
 assert(np==(int)tab.size());
 prices[0]=M;
 for(int j=1;j<=HZ;j++)prices[j]=(prices[j-1]*103+99)/100;
 U law[R+1][B+1]={},cost[R+1][HZ+1]={};
 for(int r=0;r<=R;r++)law[r][0]=S;
 cost[0][0]=S;
 int until=0;
 for(int i=0;i<np;i++){
    auto [q,v]=tab[i];
    if(i==until){
      bins.push_back({});auto& b=bins.back();b.p=q;b.d=v;
      until=i;
      while(until<np&&(q<271?until==i:tab[until].first<=q*105/100)){
        auto [y,z]=tab[until++];
        b.d=min(b.d,z);
        b.cut=max(b.cut,int((I(y)*z+M/A-1)/(M/A)));
      }
      b.lim=9999/q;
      memcpy(b.law,law,sizeof law);
      if(q<271)early++;
    }
    auto& b=bins.back();
    for(int r=0;r<=R;r++)for(int j=0;j<=HZ;j++)b.cost[r][j]+=cost[r][j]/q;
    for(int r=R;r>=1;r--)for(int j=0;j<=HZ;j++){
        int k=upper_bound(prices,prices+HZ+1,prices[j]*M/(M-v))-prices-1;
        assert(k>=j);
        cost[r][k]+=cost[r-1][j]/q;
    }
    U den=U(q)*(M-v);
    // Coupled tilted Bernoulli law after removing the r largest probabilities.
    // Use actual tilted probabilities if the dropped list dominates all retained probabilities.
    for(int r=0;r<=min(i,R);r++){
      for(int k=B;k>=0;k--)law[r][k]=U((W(law[r][k])*(k==B?den:den-M)+(k?W(law[r][k-1])*M:0))/den);
    }
 }
 for(int i=0;i<R;i++)for(int j=i+1;j<np;j++)
   assert(I(tab[i].first)*(M-tab[i].second)<=I(tab[j].first)*(M-tab[j].second));
 for(int i=0;i<=NB;i++){choose[i][0]=1;for(int j=1;j<=i;j++)choose[i][j]=choose[i-1][j-1]+choose[i-1][j];}
}

int tau0[271];

vector<vector<int>> hist;
unordered_map<U,int> dict;
U shape(U x){
 int a[11]={};
 for(int i=0;i<11;i++)while(x%P[i]==0)x/=P[i],a[i]++;
 sort(a,a+11,greater<int>());
 U code=0;for(int j=10;j>=0;j--){assert(a[j]<32);code=code*32+a[j];}
 return code;
}
void shapes(int i,int maxe,U n,U code){
 dict[code]=hist.size();vector<int> v={1};U c=code;
 while(c){int a=c&31;c>>=5;int m=v.size();for(int j=2;j<=a+1;j++)for(int k=0;k<m;k++)v.push_back(v[k]*j);}
 sort(v.begin(),v.end()); assert(v.size()<100000);hist.push_back(move(v));
 if(i<11)for(int j=1;j<=maxe&&n<=U(L)*H/P[i];j++){
  n*=P[i];shapes(i+1,j,n,code+(U(j)<<(5*i)));
 }
}
constexpr int Cut=12000;
struct Acc {
 U small[50]={};
 U big[Cut+1]={};
};
constexpr int nprice=1;
int tariff[]={115};
using Result=array<U,nprice>;
Result evaluate(Root x){
 // use a set of 24 lower rectangles on each continuous ramp for large primes
 vector<Acc> a((R+1)*(B+1));
 for(auto h:hs){
   U n=U(x.x)*h.x;
   const auto &v=as_const(hist)[as_const(dict).at(shape(n))];
   int lgt[NB+1],lge[NB+1];
   for(int j=0;j<=NB;j++){
     int t=x.t<<R;int m=1<<j;
     lgt[j]=v.end()-upper_bound(v.begin(),v.end(),t/m);
     lge[j]=v.end()-lower_bound(v.begin(),v.end(),(t+m-1)/m);
   }
   int bad[2][R+1][50]={},bad2[2][R+1][50]={};
   for(int d=1;d<=270;d++)if(n%d==0){
     for(int r=0;(x.t<<r)<=2*tau0[d]&&r<=R;r++){
       int k=x.t<<r;
       for(int i=0;i<early&&bins[i].lim>=d;i++){
          bad[0][r][i]+=tau0[d]>k;bad[1][r][i]+=tau0[d]>=k;
          if(bins[i].lim>=37*d){bad2[0][r][i]+=2*tau0[d]>k;bad2[1][r][i]+=2*tau0[d]>=k;}
       }
     }
   }
   for(int r=0;r<=R;r++)for(int s=0;s<=B;s++){
      auto& ac=a[r*(B+1)+s];
      int k=r+s,gt=0,ge=0;
      for(int j=0;j<=k;j++){
         gt+=choose[k][j]*lgt[R-r+j];ge+=choose[k][j]*lge[R-r+j];
      }
      assert(ge>gt&&ge<200000000);
      if(ge<=2)continue;
      for(int i=0;i<early;i++){
        auto &b=bins[i];if(b.cut>=I(ge)*A||i<k)continue;
        int y=ge-bad[1][r][i]-k*bad2[1][r][i];
        int z=gt-bad[0][r][i]-k*bad2[0][r][i];
        assert(0<=z&&z<=y);
        if(I(y)*A>b.cut)ac.small[i]+=I(z)*A>=b.cut?h.prob:U(W(h.prob)*(I(y)*A-b.cut)/(I(y-z)*A));
      }
      if(ge<=80)continue;
      for(int j=0;j<G;j++){
        int y=min<I>(Cut,gt+(I(ge-gt)*j)/G);
        ac.big[y]+=h.prob/G;
      }
   }
 }
 for(auto &z:a)for(int j=Cut-1;j>=0;j--)z.big[j]+=z.big[j+1];
 Result out={};
 for(int i=0;i<(int)bins.size();i++){
   auto& b=bins[i];int z=(b.cut+A-1)/A;
   if(i>=early&&z>Cut)continue;
   for(int r=0;r<=R;r++){
     if((r==0&&x.x<=b.lim)||(r==1&&x.x*37<=b.lim))continue;
     int zz=z;
     if(i>=early)for(int d=1;d<=b.lim;d++)zz+=tau0[d]>=(x.t<<r);
     if(i>=early&&zz>Cut)continue;
     U sum=0;
     for(int s=0;s<=B;s++){
       auto &ac=a[r*(B+1)+s];
       U t=i<early?ac.small[i]:ac.big[zz];
       sum+=U(W(b.law[r][s])*t/S);
     }
     if(!sum)continue;
     assert(sum<=T);
     U val=sum*M/(M-b.d);
     for(int j=0;j<=HZ;j++)if(b.cost[r][j]){
       U y=U(W(val)*prices[j]/M);
       for(int f=0;f<nprice;f++)out[f]+=U(W(b.cost[r][j])*min(y,T/1000*tariff[f])/T)/x.x;
     }
   }
 }
 return out;
}
int main(int argc,char** argv){
 assert(argc==2);L=35000;H=65000;lastP=30000;
 assert(L<=1000000&&H<=1000000&&lastP<=119993);
 setup(argv[1]);
 assert(early==46);
 for(int j=1;j<=270;j++)for(int k=j;k<=270;k+=j)tau0[k]++;
 roots(0,1,1,-1);shapes(0,31,1,0);
 U hmass=0;for(const auto& h:hs)hmass+=h.prob;assert(hmass<=T);
 cout<<ls.size()<<" "<<hs.size()<<" "<<bins.size()<<" "<<early<<" "<<hist.size()<<endl;
 Result total={};
 #pragma omp parallel for num_threads(6) schedule(dynamic,8)
 for(int j=0;j<int(ls.size());j++){
  Result a=evaluate(ls[j]);
  #pragma omp critical
  {for(int k=0;k<nprice;k++)total[k]+=a[k];}
 }
 cout<<"credit "<<total[0]<<" / "<<S<<endl;
 assert(total[0]==318937797522550ULL);
}
