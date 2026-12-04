#pragma once
/*
整环剩余类前端。

首版直接实现三个欧几里得整环：
  Z[i]，Z[w] (w^2+w+1=0)，F_q[x]。

输入 (m)_{a} 后，先把主理想 (m) 分解为素元幂；对每个素元 pi，
程序固定一套商环代表元，并把 a 的 pi 进展开逐层变成分支编号。
这样“代表元属于哪条分支”由规范化器决定，不要求人手工编号。

一般数域不在这里自行实现 Dedekind 判别法；以后由 PARI/GP 的
nfinit + idealfactor/idealprimedec 提供最大整环中的素理想数据。
*/
#include"covering.hpp"

namespace rings{
using s8=long long;

inline std::string trim(std::string s){
  size_t l=0,r=s.size();
  while(l<r&&std::isspace((unsigned char)s[l]))++l;
  while(r>l&&std::isspace((unsigned char)s[r-1]))--r;
  return s.substr(l,r-l);
}
inline void replaceAll(std::string&s,const std::string&a,const std::string&b){
  for(size_t p=0;(p=s.find(a,p))!=std::string::npos;p+=b.size())s.replace(p,a.size(),b);
}
inline s8 addChecked(s8 a,s8 b,const std::string&where){
  s8 c;if(__builtin_add_overflow(a,b,&c))throw std::runtime_error("["+where+"] Integer overflow");return c;
}
inline s8 subChecked(s8 a,s8 b,const std::string&where){
  s8 c;if(__builtin_sub_overflow(a,b,&c))throw std::runtime_error("["+where+"] Integer overflow");return c;
}
inline s8 mulChecked(s8 a,s8 b,const std::string&where){
  s8 c;if(__builtin_mul_overflow(a,b,&c))throw std::runtime_error("["+where+"] Integer overflow");return c;
}


//Z[i] 与 Z[w] 共用二元坐标；w 满足 w^2+w+1=0。
enum class QKind{Gaussian,Eisenstein};
struct QE{
  s8 a=0,b=0;
  auto operator<=>(const QE&)const=default;
};

inline QE add(QE x,QE y){return {addChecked(x.a,y.a,"quadratic add"),addChecked(x.b,y.b,"quadratic add")};}
inline QE sub(QE x,QE y){return {subChecked(x.a,y.a,"quadratic subtract"),subChecked(x.b,y.b,"quadratic subtract")};}
inline QE mul(QKind k,QE x,QE y){
  s8 a,b;
  if(k==QKind::Gaussian){
    a=subChecked(mulChecked(x.a,y.a,"quadratic multiply"),mulChecked(x.b,y.b,"quadratic multiply"),"quadratic multiply");
    b=addChecked(mulChecked(x.a,y.b,"quadratic multiply"),mulChecked(x.b,y.a,"quadratic multiply"),"quadratic multiply");
  }else{
    a=subChecked(mulChecked(x.a,y.a,"quadratic multiply"),mulChecked(x.b,y.b,"quadratic multiply"),"quadratic multiply");
    b=subChecked(addChecked(mulChecked(x.a,y.b,"quadratic multiply"),mulChecked(x.b,y.a,"quadratic multiply"),"quadratic multiply"),mulChecked(x.b,y.b,"quadratic multiply"),"quadratic multiply");
  }
  return {a,b};
}
inline QE conj(QKind k,QE x){
  if(x.b==std::numeric_limits<s8>::min())throw std::runtime_error("[quadratic conjugate] Integer overflow");
  return k==QKind::Gaussian?QE{x.a,-x.b}:QE{subChecked(x.a,x.b,"quadratic conjugate"),-x.b};
}
inline i8 norm(QKind k,QE x){
  s8 aa=mulChecked(x.a,x.a,"quadratic norm"),bb=mulChecked(x.b,x.b,"quadratic norm"),n;
  if(k==QKind::Gaussian)n=addChecked(aa,bb,"quadratic norm");
  else n=addChecked(subChecked(aa,mulChecked(x.a,x.b,"quadratic norm"),"quadratic norm"),bb,"quadratic norm");
  if(n<0)throw std::runtime_error("[quadratic norm] Integer overflow");
  return (i8)n;
}
inline bool exactDiv(QKind k,QE x,QE y,QE&ans){
  i8 n=norm(k,y);if(!n)return 0;
  QE z=mul(k,x,conj(k,y));
  if(z.a%(s8)n||z.b%(s8)n)return 0;
  ans={z.a/(s8)n,z.b/(s8)n};return 1;
}
inline bool divides(QKind k,QE p,QE x){QE q;return exactDiv(k,x,p,q);}

inline std::vector<QE>units(QKind k){
  if(k==QKind::Gaussian)return {{1,0},{-1,0},{0,1},{0,-1}};
  return {{1,0},{-1,0},{0,1},{0,-1},{1,1},{-1,-1}};
}
//同伴元取字典序最大的 (a,b)，只为得到稳定 TreeId，不改变主理想。
inline QE canonical(QKind k,QE x){
  QE ans=mul(k,x,units(k)[0]);
  for(QE u:units(k))ans=std::max(ans,mul(k,x,u));
  return ans;
}
inline std::string show(QKind k,QE x){
  std::string v=k==QKind::Gaussian?"i":"w";
  std::ostringstream os;
  if(x.a||!x.b)os<<x.a;
  if(x.b){
    if(x.a&&x.b>0)os<<"+";
    if(x.b==-1)os<<"-";
    else if(x.b!=1)os<<x.b;
    os<<v;
  }
  return os.str();
}

inline QE parseQE(std::string s,QKind k){
  s=trim(s);replaceAll(s,"ω","w");replaceAll(s,"*","");
  std::string t;
  for(size_t i=0;i<s.size();++i){
    if(s[i]=='_'){
      if(i+1<s.size()&&(s[i+1]=='+'||s[i+1]=='-'))continue;
      t+='+';
    }else if(!std::isspace((unsigned char)s[i]))t+=s[i];
  }
  s=std::move(t);if(s.empty())throw std::runtime_error("[quadratic parse] Empty element");
  char var=k==QKind::Gaussian?'i':'w';
  s8 a=0,b=0;size_t p=0;
  while(p<s.size()){
    int sign=1;
    if(s[p]=='+'||s[p]=='-')sign=s[p++]=='-'?-1:1;
    size_t q=p;
    while(q<s.size()&&s[q]!='+'&&s[q]!='-')++q;
    if(q==p)throw std::runtime_error("[quadratic parse] Empty term in "+s);
    std::string u=s.substr(p,q-p);p=q;
    bool imag=u.back()==var;
    if(imag)u.pop_back();
    if(u.find(var)!=std::string::npos||(u.empty()&&!imag))
      throw std::runtime_error("[quadratic parse] Bad term in "+s);
    s8 c=u.empty()?1:std::stoll(u);
    if(imag)b+=sign*c;else a+=sign*c;
  }
  return {a,b};
}

//欧几里得二次环中的试除分解。只枚举范数不超过 sqrt(N) 的候选；
//候选数过大时明确要求切换 PARI，而不是悄悄运行很久。
inline std::vector<QE>factor(QKind k,QE x){
  if(!norm(k,x))throw std::runtime_error("[quadratic factor] Modulus cannot be 0");
  std::vector<QE>ans;
  while(norm(k,x)>1){
    i8 N=norm(k,x),limit=(i8)std::sqrt((long double)N);
    while((limit+1)<=N/(limit+1))++limit;
    while(limit>N/limit)--limit;
    i8 B=(i8)std::sqrt((long double)(2*limit))+2;
    if(B>1600)throw std::runtime_error(
      "[quadratic factor] Native trial region is too large; use the PARI backend");

    std::optional<QE>best; i8 bestN=0;
    std::set<QE>seen;
    for(s8 a=-(s8)B;a<=(s8)B;++a)for(s8 b=-(s8)B;b<=(s8)B;++b){
      QE y=canonical(k,{a,b});i8 m=norm(k,y);
      if(m<=1||m>limit||!seen.insert(y).second)continue;
      QE q;if(!exactDiv(k,x,y,q))continue;
      if(!best||m<bestN||(m==bestN&&y<*best))best=y,bestN=m;
    }
    QE p=best?*best:canonical(k,x),q;
    if(!exactDiv(k,x,p,q))throw std::runtime_error("[quadratic factor] Internal division failure");
    ans.push_back(p);x=q;
  }
  std::sort(ans.begin(),ans.end(),[&](QE a,QE b){
    i8 A=norm(k,a),B=norm(k,b);return A!=B?A<B:a<b;
  });
  return ans;
}

inline std::vector<QE>residueReps(QKind k,QE p){
  i8 q=norm(k,p);
  if(q>4096)throw std::runtime_error("[quadratic residue] Branch arity exceeds 4096");
  std::vector<QE>ans{{0,0}};
  for(s8 r=1;ans.size()<q;++r){
    std::vector<QE>cand;
    for(s8 a=-r;a<=r;++a)for(s8 b=-r;b<=r;++b)
      if(std::max(std::llabs(a),std::llabs(b))==r)cand.push_back({a,b});
    std::sort(cand.begin(),cand.end(),[&](QE a,QE b){
      i8 A=norm(k,a),B=norm(k,b);return A!=B?A<B:a<b;
    });
    for(QE x:cand){
      bool fresh=1;
      for(QE y:ans)if(divides(k,p,sub(x,y))){fresh=0;break;}
      if(fresh)ans.push_back(x);
      if(ans.size()==q)break;
    }
  }
  return ans;
}
inline size_t branchOf(QKind k,QE p,QE x,const std::vector<QE>&rep){
  for(size_t i=0;i<rep.size();++i)if(divides(k,p,sub(x,rep[i])))return i;
  throw std::runtime_error("[quadratic residue] No residue representative found");
}


//有限域。q=p^k 时，元素编号是基 p 系数向量；扩域使用自动选择的首个
//字典序不可约多项式，因此同一个 q 在所有输入中有同一套规范表示。
class FiniteField{
  i8 p_=0,q_=0;int k_=0;
  std::vector<i8>mod_;

  static void trimP(std::vector<i8>&a){while(a.size()>1&&!a.back())a.pop_back();}
  static std::vector<i8>remP(std::vector<i8>a,const std::vector<i8>&b,i8 p){
    trimP(a);int d=(int)b.size()-1;
    while((int)a.size()-1>=d){
      i8 c=a.back()%p,shift=a.size()-b.size();
      for(size_t i=0;i<b.size();++i)a[i+shift]=(a[i+shift]+p-c*b[i]%p)%p;
      trimP(a);
    }
    return a;
  }
  static bool irreducible(const std::vector<i8>&f,i8 p){
    int n=(int)f.size()-1;
    for(int d=1;d<=n/2;++d){
      i8 total=1;for(int i=0;i<d;++i)total*=p;
      for(i8 code=0;code<total;++code){
        std::vector<i8>g(d+1);i8 z=code;
        for(int i=0;i<d;++i)g[i]=z%p,z/=p;
        g[d]=1;if(remP(f,g,p).size()==1&&!remP(f,g,p)[0])return 0;
      }
    }
    return 1;
  }
  void chooseMod(){
    if(k_==1){mod_={0,1};return;}
    i8 total=1;for(int i=0;i<k_;++i)total*=p_;
    for(i8 code=1;code<total;++code){
      std::vector<i8>f(k_+1);i8 z=code;
      for(int i=0;i<k_;++i)f[i]=z%p_,z/=p_;
      f[k_]=1;
      if(irreducible(f,p_)){mod_=std::move(f);return;}
    }
    throw std::runtime_error("[finite field] Cannot choose an irreducible polynomial");
  }
  std::vector<i8>digits(i8 x,int n=-1)const{
    if(n<0)n=k_;
    std::vector<i8>a(n);
    for(int i=0;i<n;++i)a[i]=x%p_,x/=p_;
    return a;
  }
  i8 encode(const std::vector<i8>&a)const{
    i8 x=0,m=1;for(int i=0;i<k_;++i)x+=(i<(int)a.size()?a[i]:0)*m,m*=p_;return x;
  }
public:
  explicit FiniteField(i8 q):q_(q){
    if(q<2)throw std::runtime_error("[finite field] q must be a prime power");
    for(i8 p=2;p<=q/p;++p)if(q%p==0){p_=p;break;}
    if(!p_)p_=q;
    i8 x=q;while(x%p_==0)x/=p_,++k_;
    if(x!=1||!isPrime(p_))throw std::runtime_error("[finite field] q must be a prime power");
    if(q_>65536)throw std::runtime_error("[finite field] q exceeds the first-version limit 65536");
    chooseMod();
  }
  i8 q()const{return q_;}
  i8 add(i8 a,i8 b)const{
    auto A=digits(a),B=digits(b);for(int i=0;i<k_;++i)A[i]=(A[i]+B[i])%p_;return encode(A);
  }
  i8 neg(i8 a)const{
    auto A=digits(a);for(i8&x:A)x=x?(p_-x):0;return encode(A);
  }
  i8 sub(i8 a,i8 b)const{return add(a,neg(b));}
  i8 mul(i8 a,i8 b)const{
    auto A=digits(a),B=digits(b);std::vector<i8>c(2*k_-1);
    for(int i=0;i<k_;++i)for(int j=0;j<k_;++j)c[i+j]=(c[i+j]+A[i]*B[j])%p_;
    for(int d=2*k_-2;d>=k_;--d){
      i8 z=c[d];if(!z)continue;
      for(int j=0;j<k_;++j)c[d-k_+j]=(c[d-k_+j]+p_-z*mod_[j]%p_)%p_;
    }
    c.resize(k_);return encode(c);
  }
  i8 power(i8 a,i8 e)const{i8 r=1;for(;e;e>>=1,a=mul(a,a))if(e&1)r=mul(r,a);return r;}
  i8 inv(i8 a)const{if(!a)throw std::runtime_error("[finite field] Division by 0");return power(a,q_-2);}
  std::string model()const{
    if(k_==1)return "F_"+std::to_string(q_);
    std::ostringstream os;os<<"F_"<<q_<<"=F_"<<p_<<"[u]/(";
    bool first=1;for(int i=k_;i>=0;--i)if(mod_[i]){
      if(!first)os<<"+";
      first=0;
      if(mod_[i]!=1||i==0)os<<mod_[i];
      if(i)os<<"u"<<(i==1?"":"^"+std::to_string(i));
    }
    return os.str()+")";
  }
};

struct Poly{std::vector<i8>c{0};};
inline void trim(Poly&a){while(a.c.size()>1&&!a.c.back())a.c.pop_back();}
inline int degree(const Poly&a){return (int)a.c.size()-1;}
inline bool zero(const Poly&a){return a.c.size()==1&&!a.c[0];}
inline Poly add(const FiniteField&F,Poly a,const Poly&b){
  a.c.resize(std::max(a.c.size(),b.c.size()));
  for(size_t i=0;i<b.c.size();++i)a.c[i]=F.add(a.c[i],b.c[i]);
  trim(a);return a;
}
inline Poly sub(const FiniteField&F,Poly a,const Poly&b){
  a.c.resize(std::max(a.c.size(),b.c.size()));
  for(size_t i=0;i<b.c.size();++i)a.c[i]=F.sub(a.c[i],b.c[i]);
  trim(a);return a;
}
inline Poly mul(const FiniteField&F,const Poly&a,const Poly&b){
  Poly c;c.c.assign(a.c.size()+b.c.size()-1,0);
  for(size_t i=0;i<a.c.size();++i)for(size_t j=0;j<b.c.size();++j)
    c.c[i+j]=F.add(c.c[i+j],F.mul(a.c[i],b.c[j]));
  trim(c);return c;
}
inline std::pair<Poly,Poly>divmod(const FiniteField&F,Poly a,const Poly&b){
  if(zero(b))throw std::runtime_error("[polynomial] Division by 0");
  Poly q;q.c.assign(std::max(1,degree(a)-degree(b)+1),0);i8 inv=F.inv(b.c.back());
  while(!zero(a)&&degree(a)>=degree(b)){
    int d=degree(a)-degree(b);i8 z=F.mul(a.c.back(),inv);q.c[d]=F.add(q.c[d],z);
    for(int i=0;i<=degree(b);++i)a.c[i+d]=F.sub(a.c[i+d],F.mul(z,b.c[i]));
    trim(a);
  }
  trim(q);return {q,a};
}
inline Poly monic(const FiniteField&F,Poly a){
  if(zero(a))return a;
  i8 z=F.inv(a.c.back());for(i8&x:a.c)x=F.mul(x,z);return a;
}
inline std::string show(const Poly&a){
  std::ostringstream os;bool first=1;
  for(int i=degree(a);i>=0;--i)if(a.c[i]){
    if(!first)os<<"+";
    first=0;
    if(a.c[i]!=1||i==0)os<<a.c[i];
    if(i)os<<"x"<<(i==1?"":"^"+std::to_string(i));
  }
  return first?"0":os.str();
}
inline Poly parsePoly(std::string s,const FiniteField&F){
  s=trim(s);replaceAll(s,"*","");std::string t;
  for(char c:s)if(!std::isspace((unsigned char)c))t+=c;
  s=std::move(t);
  if(s.empty())throw std::runtime_error("[polynomial parse] Empty polynomial");
  Poly ans;size_t p=0;
  while(p<s.size()){
    int sign=1;if(s[p]=='+'||s[p]=='-')sign=s[p++]=='-'?-1:1;
    size_t q=p;while(q<s.size()&&s[q]!='+'&&s[q]!='-')++q;
    std::string u=s.substr(p,q-p);p=q;if(u.empty())throw std::runtime_error("[polynomial parse] Empty term");
    size_t x=u.find('x');int e=0;i8 c=1;
    if(x==std::string::npos)c=std::stoull(u)%F.q();
    else{
      if(x)c=std::stoull(u.substr(0,x))%F.q();
      e=1;if(x+1<u.size()){
        if(u[x+1]!='^')throw std::runtime_error("[polynomial parse] Expected ^");
        e=std::stoi(u.substr(x+2));
      }
    }
    if(sign<0)c=F.neg(c);
    ans.c.resize(std::max(ans.c.size(),(size_t)e+1));
    ans.c[e]=F.add(ans.c[e],c);
  }
  trim(ans);return ans;
}

inline i8 powerLimit(i8 a,int e,i8 limit){
  i8 r=1;while(e--){if(a&&r>limit/a)return limit+1;r*=a;}return r;
}
inline std::vector<Poly>factor(const FiniteField&F,Poly f){
  if(zero(f))throw std::runtime_error("[polynomial factor] Modulus cannot be 0");
  f=monic(F,std::move(f));std::vector<Poly>ans;
  while(degree(f)>0){
    bool found=0;Poly take,quot;
    for(int d=1;d<=degree(f)/2&&!found;++d){
      i8 total=powerLimit(F.q(),d,1000000);
      if(total>1000000)throw std::runtime_error("[polynomial factor] Search exceeds 1000000 candidates");
      for(i8 code=0;code<total;++code){
        Poly g;g.c.resize(d+1);i8 z=code;
        for(int i=0;i<d;++i)g.c[i]=z%F.q(),z/=F.q();
        g.c[d]=1;
        auto [q,r]=divmod(F,f,g);
        if(zero(r)){take=std::move(g);quot=std::move(q);found=1;break;}
      }
    }
    if(!found){ans.push_back(f);break;}
    ans.push_back(std::move(take));f=std::move(quot);
  }
  std::sort(ans.begin(),ans.end(),[](const Poly&a,const Poly&b){return show(a)<show(b);});
  return ans;
}


struct FactorInfo{
  std::string axis,prime;
  i8 arity=0;
  std::vector<i8>branch;
  std::vector<std::string>representative;
};
struct TermInfo{
  std::string source,modulus,residue,tree;
  std::vector<FactorInfo>factor;
};
struct Result{
  std::string domain,field_model,source;
  std::vector<TermInfo>term;
  std::vector<std::string>proof;
  Node value=I0{};
};

inline Node buildBox(const std::vector<FactorInfo>&f){
  Node box=I1{};
  for(size_t j=f.size();j-->0;){
    for(size_t k=f[j].branch.size();k-->0;){
      auto tree=std::make_unique<Tree>(f[j].arity,0,-1ull,f[j].axis);
      (*tree)[f[j].branch[k]]=std::move(box);box=std::move(tree);
    }
  }
  return box;
}

inline std::pair<Node,TermInfo>compile(QKind k,const std::string&m,const std::string&r){
  QE mod=parseQE(m,k),res=parseQE(r,k);auto ff=factor(k,mod);
  std::map<std::string,std::pair<QE,int>>group;
  std::string domain=k==QKind::Gaussian?"Z[i]":"Z[w]";
  for(QE p:ff){std::string id=domain+":("+show(k,p)+")";auto&g=group[id];g.first=p;++g.second;}
  TermInfo info;info.source="("+m+")_{"+r+"}";info.modulus=show(k,mod);info.residue=show(k,res);
  for(auto&[id,g]:group){
    auto [p,e]=g;auto rep=residueReps(k,p);FactorInfo x;
    x.axis=id;x.prime=show(k,p);x.arity=norm(k,p);
    QE now=res;
    for(int d=0;d<e;++d){
      size_t b=branchOf(k,p,now,rep);x.branch.push_back(b);x.representative.push_back(show(k,rep[b]));
      QE next;if(!exactDiv(k,sub(now,rep[b]),p,next))throw std::runtime_error("[quadratic digit] Internal division failure");
      now=next;
    }
    info.factor.push_back(std::move(x));
  }
  Node box=buildBox(info.factor);info.tree=show(box);return {std::move(box),std::move(info)};
}

inline std::pair<Node,TermInfo>compile(const FiniteField&F,const std::string&m,const std::string&r){
  Poly mod=parsePoly(m,F),res=parsePoly(r,F);auto ff=factor(F,mod);
  struct G{Poly p;int e=0;};std::map<std::string,G>group;
  for(Poly p:ff){auto&g=group[show(p)];g.p=p;++g.e;}
  TermInfo info;info.source="("+m+")_{"+r+"}";info.modulus=show(monic(F,mod));info.residue=show(res);
  for(auto&[name,g]:group){
    int d=degree(g.p);i8 arity=powerLimit(F.q(),d,4096);
    if(arity>4096)throw std::runtime_error("[polynomial residue] Branch arity exceeds 4096");
    FactorInfo x;x.axis="F_"+std::to_string(F.q())+"[x]:("+name+")";x.prime=name;x.arity=arity;
    Poly now=res;
    for(int j=0;j<g.e;++j){
      auto [q,rem]=divmod(F,now,g.p);(void)q;i8 branch=0,mul=1;
      for(int i=0;i<d;++i)branch+=(i<(int)rem.c.size()?rem.c[i]:0)*mul,mul*=F.q();
      x.branch.push_back(branch);x.representative.push_back(show(rem));
      Poly delta=sub(F,now,rem);auto [next,zeroRem]=divmod(F,delta,g.p);
      if(!zero(zeroRem))throw std::runtime_error("[polynomial digit] Internal division failure");
      now=std::move(next);
    }
    info.factor.push_back(std::move(x));
  }
  Node box=buildBox(info.factor);info.tree=show(box);return {std::move(box),std::move(info)};
}

inline std::vector<std::pair<std::string,std::string>>classes(const std::string&src){
  std::vector<std::pair<std::string,std::string>>ans;size_t p=0;
  auto skip=[&]{while(p<src.size()&&std::isspace((unsigned char)src[p]))++p;};
  while(1){
    skip();if(p==src.size())break;if(src[p]!='(')throw std::runtime_error("[ring parse] Expected '('");
    size_t l=++p;int dep=1;
    while(p<src.size()&&dep){if(src[p]=='(')++dep;else if(src[p]==')')--dep;if(dep)++p;}
    if(dep)throw std::runtime_error("[ring parse] Unclosed modulus");
    std::string mod=src.substr(l,p-l);++p;skip();
    if(p>=src.size()||(src[p]!='_'&&src[p]!='*'))
      throw std::runtime_error("[ring parse] Expected '_' or '*'");
    ++p;
    skip();
    if(p>=src.size()||src[p++]!='{')throw std::runtime_error("[ring parse] Residue must use {...}");
    l=p;dep=1;
    while(p<src.size()&&dep){if(src[p]=='{')++dep;else if(src[p]=='}')--dep;if(dep)++p;}
    if(dep)throw std::runtime_error("[ring parse] Unclosed residue");
    ans.emplace_back(trim(mod),trim(src.substr(l,p-l)));++p;skip();
    if(p==src.size())break;
    if(src[p++]!='+')throw std::runtime_error("[ring parse] Expected '+' between classes");
  }
  if(ans.empty())throw std::runtime_error("[ring parse] No residue class");
  return ans;
}

inline bool recognizes(const std::string&source){
  size_t colon=source.find(':');if(colon==std::string::npos)return 0;
  std::string domain=trim(source.substr(0,colon));replaceAll(domain,"ω","w");
  if(domain=="Z[i]"||domain=="Zi"||domain=="Z[w]"||domain=="Zw")return 1;
  return std::regex_match(domain,std::regex(R"(F_?\{?([0-9]+)\}?\[x\])"));
}

inline Result parse(const std::string&source){
  size_t colon=source.find(':');
  if(colon==std::string::npos)throw std::runtime_error("[ring parse] Expected DOMAIN: expression");
  std::string domain=trim(source.substr(0,colon)),body=source.substr(colon+1);
  replaceAll(domain,"ω","w");Result ans;ans.domain=domain;ans.source=source;ans.value=I0{};
  std::optional<FiniteField> F;
  QKind kind=QKind::Gaussian;bool quad=0;
  if(domain=="Z[i]"||domain=="Zi")quad=1,kind=QKind::Gaussian,ans.domain="Z[i]";
  else if(domain=="Z[w]"||domain=="Zw")quad=1,kind=QKind::Eisenstein,ans.domain="Z[w]";
  else{
    std::smatch m;
    if(!std::regex_match(domain,m,std::regex(R"(F_?\{?([0-9]+)\}?\[x\])")))
      throw std::runtime_error("[ring parse] Supported domains: Z[i], Z[w], F_q[x]");
    F.emplace(std::stoull(m[1].str()));ans.domain="F_"+std::to_string(F->q())+"[x]";ans.field_model=F->model();
  }
  size_t k=0;
  for(auto&[mod,res]:classes(body)){
    auto [box,info]=quad?compile(kind,mod,res):compile(*F,mod,res);
    std::string before=show(ans.value),term=show(box);Node next=plus(ans.value,box);
    ans.proof.push_back("U_"+std::to_string(++k)+" = ("+before+") + ("+term+") = "+show(next));
    ans.value=std::move(next);ans.term.push_back(std::move(info));
  }
  return ans;
}

inline void report(const Result&a){
  std::cout<<"整环: "<<a.domain<<"\n";
  if(!a.field_model.empty())std::cout<<"有限域模型: "<<a.field_model<<"\n";
  for(size_t i=0;i<a.term.size();++i){
    const auto&t=a.term[i];std::cout<<"\n["<<i+1<<"] "<<t.source<<"\n";
    std::cout<<"  规范模数: "<<t.modulus<<"，代表元: "<<t.residue<<"\n";
    if(t.factor.empty())std::cout<<"  单位模：该剩余类为全集\n";
    for(const auto&f:t.factor){
      std::cout<<"  素坐标: "<<f.axis<<"，N="<<f.arity<<"，深度="<<f.branch.size()<<"\n";
      for(size_t d=0;d<f.branch.size();++d)
        std::cout<<"    第 "<<d+1<<" 层: 代表元 "<<f.representative[d]<<" -> 分支 "<<f.branch[d]<<"\n";
    }
    std::cout<<"  规范树: "<<t.tree<<"\n";
  }
  std::cout<<"\n=== 符号加法 ===\nU_0 = 0\n";
  for(const auto&s:a.proof)std::cout<<s<<"\n";
  std::cout<<"结论: U="<<a.value<<"\n";
}
}
