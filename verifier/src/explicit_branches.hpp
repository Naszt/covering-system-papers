#pragma once
#include "construction_frontend.hpp"

//搜索结果的只读导出器。所有数字原子变为路径，箭头递归位仍是 p-1。
//相同的已定位子式重新共享；原来同名的模板若选中了不同位置，分别命名。
namespace explicit_branches {
using namespace construction_frontend;

class Writer {
  enum class Form { Leaf, Prefix, Split, Arrow, Sum, Product };
  struct Expr {
    Form form; i8 prime=0; std::string word;
    std::vector<size_t> child;
  };
  std::vector<Expr> expr;
  std::map<std::string,size_t> unique;
  std::unordered_map<const Term*,std::string> hints;
  std::map<size_t,std::string> preferred;
  std::vector<size_t> roots;
  std::vector<std::string> labels;

  size_t intern(Expr e) {
    std::ostringstream key; key<<(int)e.form<<':'<<e.prime<<':'<<e.word<<';';
    for(auto c:e.child)key<<c<<',';
    if(auto at=unique.find(key.str());at!=unique.end())return at->second;
    size_t id=expr.size();expr.push_back(std::move(e));unique.emplace(key.str(),id);return id;
  }
  size_t leaf(const std::string&s){return intern({Form::Leaf,0,s,{}});}
  bool isZero(size_t id)const{return expr[id].form==Form::Leaf&&expr[id].word=="0";}
  bool isOne(size_t id)const{return expr[id].form==Form::Leaf&&expr[id].word=="1";}
  static std::string digits(i8 q,const std::vector<i8>&word){
    std::string s;for(auto d:word){if(!s.empty()&&q>10)s+=',';s+=std::to_string(d);}return s;
  }
  size_t wrap(i8 q,std::string w,size_t child){
    if(isZero(child))return child;
    if(expr[child].form==Form::Prefix&&expr[child].prime==q){
      if(q>10)w+=',';w+=expr[child].word;child=expr[child].child[0];}
    return intern({Form::Prefix,q,w,{child}});
  }
  size_t prefix(i8 q,std::vector<i8>word,size_t child){return wrap(q,digits(q,word),child);}
  size_t compose(size_t a,size_t b){
    if(isZero(a)||isZero(b))return leaf("0");
    if(isOne(a))return b;if(isOne(b))return a;
    if(expr[a].form==Form::Prefix){auto head=expr[a];
      return wrap(head.prime,head.word,compose(head.child[0],b));}
    return intern({Form::Product,0,"",{a,b}});
  }
  std::vector<i8> chosen(const Term*u,const BranchPlacement&p)const{
    auto standard=defaultPlacement(u);auto at=p.find(u);
    auto v=at==p.end()?standard:at->second;
    if(v.size()!=standard.size())throw std::runtime_error("[明确分支] 代表元长度错误");
    if(u->fixed_placement&&v!=standard)
      throw std::runtime_error("[明确分支] 不允许改动已经写明的路径");
    if(u->kind==Kind::Atom){i8 n=u->value;size_t at=0;
      for(i8 q=2;q<=n/q;++q)while(n%q==0){n/=q;if(v[at++]>=q)
        throw std::runtime_error("[明确分支] 原子数码越界");}
      if(n>1&&v[at++]>=n)throw std::runtime_error("[明确分支] 原子数码越界");
    }else{std::vector<bool>seen(u->prime);
      for(size_t i=0;i<u->prime;++i){if(v[i]>=u->prime||seen[v[i]])
          throw std::runtime_error("[明确分支] 非法分支置换");seen[v[i]]=true;}
      for(size_t i=u->prime;i<v.size();++i)if(v[i]>=u->prime)
        throw std::runtime_error("[明确分支] 箭头前缀数码越界");
      if(u->kind==Kind::Arrow&&v[u->prime-1]!=u->prime-1)
        throw std::runtime_error("[明确分支] 搜索结果改变了递归位，不能写成原定义的 p↑；请使用 --solve-reps");
    }return v;
  }
  size_t build(const Ptr&u,const BranchPlacement&p,
      std::unordered_map<const Term*,size_t>&memo){
    if(auto at=memo.find(u.get());at!=memo.end())return at->second;
    size_t result=0;
    if(u->kind==Kind::Empty||u->kind==Kind::Covered)result=leaf("0");
    else if(u->kind==Kind::Unit)result=leaf("1");
    else if(u->kind==Kind::Atom){auto v=chosen(u.get(),p);i8 n=u->value;size_t at=0;
      std::vector<size_t>factors;
      for(i8 q=2;q<=n/q;++q)if(n%q==0){std::vector<i8>word;
        while(n%q==0)n/=q,word.push_back(v[at++]);std::reverse(word.begin(),word.end());
        factors.push_back(prefix(q,std::move(word),leaf("1")));}
      if(n>1)factors.push_back(prefix(n,{v[at++]},leaf("1")));
      if(factors.empty())throw std::runtime_error("[明确分支] 非法数字原子");
      result=leaf("1");for(auto f:factors)result=compose(result,f);
    }else if(u->kind==Kind::Sum||u->kind==Kind::Product){std::vector<size_t>child;
      bool product=u->kind==Kind::Product,zero=false;
      for(const auto&v:u->child){auto c=build(v,p,memo);
        if(product&&isZero(c)){zero=true;break;}
        if(product?isOne(c):isZero(c))continue;child.push_back(c);}
      if(zero)result=leaf("0");else if(child.empty())result=leaf(product?"1":"0");
      else if(product){result=leaf("1");for(auto c:child)result=compose(result,c);}
      else result=child.size()==1?child[0]:intern({Form::Sum,0,"",std::move(child)});
    }else{auto v=chosen(u.get(),p);std::vector<size_t>child(u->prime,leaf("0"));
      for(size_t i=0;i<u->child.size();++i)child[v[i]]=build(u->child[i],p,memo);
      if(u->kind==Kind::Split){size_t count=0,where=0;
        for(size_t i=0;i<child.size();++i)if(!isZero(child[i]))++count,where=i;
        if(!count)result=leaf("0");else if(count==1)result=prefix(u->prime,{(i8)where},child[where]);
        else result=intern({Form::Split,u->prime,"",std::move(child)});
      }else{child.resize(u->prime-1);while(child.size()>1&&isZero(child.back()))child.pop_back();
        result=intern({Form::Arrow,u->prime,"",std::move(child)});
        if(u->power>1){std::vector<i8>word(v.begin()+u->prime,v.end());
          std::reverse(word.begin(),word.end());result=prefix(u->prime,std::move(word),result);}}
    }
    memo.emplace(u.get(),result);
    if(auto at=hints.find(u->prototype);at!=hints.end()){
      auto old=preferred.find(result);if(old==preferred.end()||at->second.size()<old->second.size())
        preferred[result]=at->second;}
    return result;
  }
public:
  void hint(const Ptr&u,const std::string&name){
    auto at=hints.find(u->prototype);
    if(at==hints.end()||name.size()<at->second.size())hints[u->prototype]=name;
  }
  void add(const Ptr&u,const BranchPlacement&p,const std::string&name){
    std::unordered_map<const Term*,size_t>memo;
    roots.push_back(build(u,p,memo));labels.push_back(name);
  }
  //严格比较两个已定位表达式 DAG；只使用上面逐节点的路径展开规则，
  //不把覆盖采样、节点编号相同或宏接口通过当作表达式等价。
  bool sameRoot(const Writer&other,size_t index,std::string*why=nullptr)const{
    if(index>=roots.size()||index>=other.roots.size())return false;
    std::set<std::pair<size_t,size_t>>seen;
    std::function<bool(size_t,size_t)>equal=[&](size_t a,size_t b){
      if(!seen.emplace(a,b).second)return true;
      const auto&x=expr[a];const auto&y=other.expr[b];
      if(x.form!=y.form||x.prime!=y.prime||x.word!=y.word||x.child.size()!=y.child.size()){
        if(why)*why="forms="+std::to_string((int)x.form)+","+std::to_string((int)y.form)+
          " prime="+std::to_string(x.prime)+","+std::to_string(y.prime)+
          " word="+x.word+","+y.word+" children="+std::to_string(x.child.size())+","+std::to_string(y.child.size());
        return false;}
      for(size_t i=0;i<x.child.size();++i)if(!equal(x.child[i],y.child[i]))return false;
      return true;
    };return equal(roots[index],other.roots[index]);
  }
  std::string write()const{
    std::vector<size_t>used(expr.size()),length(expr.size());
    std::vector<bool>reachable(expr.size());std::function<void(size_t)>visit=[&](size_t id){
      if(reachable[id])return;reachable[id]=true;
      for(auto c:expr[id].child)++used[c],visit(c);};
    for(auto id:roots)visit(id);
    for(auto id:roots)++used[id];
    std::map<size_t,std::string>name;std::set<std::string>taken(labels.begin(),labels.end());
    for(size_t i=0;i<roots.size();++i)name.try_emplace(roots[i],labels[i]);
    for(size_t i=0;i<expr.size();++i){const auto&e=expr[i];
      if(!reachable[i])continue;
      length[i]=e.word.size()+12;for(auto c:e.child)length[i]=std::min<size_t>(10000,length[i]+length[c]);
      if(name.contains(i)){length[i]=name.at(i).size()+1;continue;}
      bool simple=e.form==Form::Leaf||(e.form==Form::Prefix&&isOne(e.child[0]));
      if(simple||name.contains(i)||!((used[i]>1&&length[i]>45)||length[i]>180))continue;
      auto at=preferred.find(i);std::string base=at==preferred.end()?"B"+std::to_string(i):at->second;
      std::string candidate=base;size_t suffix=1;
      while(taken.contains(candidate))candidate=base+"_"+std::to_string(++suffix);
      name[i]=candidate;taken.insert(candidate);length[i]=candidate.size()+1;
    }
    std::vector<std::vector<size_t>>pools;
    std::map<size_t,std::tuple<size_t,size_t,size_t>>pool_use;
    bool writing_pool=false;
    std::function<std::string(size_t,bool)>render=[&](size_t id,bool define){
      if(!define)if(auto at=name.find(id);at!=name.end())return "$"+at->second;
      const auto&e=expr[id];if(e.form==Form::Leaf)return e.word;
      if(e.form==Form::Prefix){auto s=std::to_string(e.prime)+"_{"+e.word+"}";
        if(isOne(e.child[0]))return s;
        auto c=e.child[0];bool bare=expr[c].form==Form::Arrow&&!name.contains(c);
        return s+(bare?"":"·")+render(c,false);}
      if(e.form==Form::Arrow&&e.prime==2&&e.child.size()==1&&isOne(e.child[0]))return std::string("2↑");
      std::string s;const bool binary=e.form==Form::Sum||e.form==Form::Product;
      s=binary?"(":std::to_string(e.prime)+(e.form==Form::Arrow?"↑(":"(");
      if(!writing_pool)if(auto at=pool_use.find(id);at!=pool_use.end()){
        auto [pool,begin,end]=at->second;
        return s+"@P"+std::to_string(pool+1)+"["+std::to_string(begin+1)+":"+std::to_string(end)+"])";
      }
      for(size_t i=0;i<e.child.size();++i){if(i)s+=binary?(e.form==Form::Sum?"+":"·"):",";
        size_t end=i+1;
        if(!binary&&isZero(e.child[i]))while(end<e.child.size()&&isZero(e.child[end]))++end;
        if(end-i>=4){s+="repeat(0,"+std::to_string(end-i)+")";i=end-1;}
        else s+=render(e.child[i],false);}return s+")";
    };
    //从实际固定的输入序列中提取共享池；切片的次序仍完全明确。
    //只选择能够节省文字的池，不重新排列任何输入。
    std::map<std::vector<size_t>,std::vector<size_t>>sequences;
    for(size_t i=0;i<expr.size();++i)if(reachable[i]&&expr[i].child.size()>=4&&
        (expr[i].form==Form::Arrow||expr[i].form==Form::Split))sequences[expr[i].child].push_back(i);
    std::map<std::vector<size_t>,size_t>cost;
    for(const auto&[seq,ids]:sequences){size_t size=seq.size();
      for(auto id:seq)size+=render(id,false).size();cost[seq]=size;(void)ids;}
    while(pools.size()<40){long long best=0;std::vector<size_t>candidate;
      for(const auto&[pool,owners]:sequences){(void)owners;
        if(pool.size()<8)continue;
        //大量空位直接用 repeat(0,n) 更容易读，不另造跨节的零序列池。
        if(std::count_if(pool.begin(),pool.end(),[&](size_t id){return isZero(id);})*4>pool.size())continue;
        long long gain=-(long long)cost[pool]-25;
        for(const auto&[seq,ids]:sequences)if(seq.size()<=pool.size()&&!pool_use.contains(ids[0])){
          auto at=std::search(pool.begin(),pool.end(),seq.begin(),seq.end());
          if(at!=pool.end())gain+=(long long)ids.size()*((long long)cost[seq]-18);}
        if(gain>best){best=gain;candidate=pool;}}
      if(candidate.empty())break;
      size_t pool=pools.size();pools.push_back(candidate);
      for(const auto&[seq,ids]:sequences)if(seq.size()<=candidate.size()&&!pool_use.contains(ids[0])){
        auto at=std::search(candidate.begin(),candidate.end(),seq.begin(),seq.end());
        if(at==candidate.end())continue;size_t begin=at-candidate.begin();
        for(auto id:ids)pool_use[id]={pool,begin,begin+seq.size()};}
    }
    std::ostringstream out;
    out<<"# 所有路径、分叉输入和箭头输入均已写定；箭头递归位为 p-1。\n"
      <<"# 此文件列出实际新增的类；x 标注在新增贡献中为 0。重复子式只命名一次。\n";
    writing_pool=true;
    for(size_t i=0;i<pools.size();++i){
      const auto&owners=sequences.at(pools[i]);
      for(auto owner:owners)if(auto at=name.find(owner);at!=name.end()){
        out<<"# P"<<i+1<<"："<<at->second<<" 的固定有序输入。\n";break;}
      out<<"list P"<<i+1<<" = [\n  ";size_t column=2;
      for(size_t j=0;j<pools[i].size();++j){auto item=render(pools[i][j],false);
        size_t end=j+1;if(isZero(pools[i][j]))while(end<pools[i].size()&&isZero(pools[i][end]))++end;
        if(end-j>=4){item="repeat(0,"+std::to_string(end-j)+")";j=end-1;}
        if(column>2&&column+item.size()+1>110){out<<"\n  ";column=2;}
        out<<item;column+=item.size();if(j+1<pools[i].size())out<<',',++column;}
      out<<"\n];\n";}
    writing_pool=false;
    for(const auto&[id,label]:name){
      if(std::find(labels.begin(),labels.end(),label)!=labels.end())out<<"\n# 顶层模块 "<<label<<"\n";
      out<<"let "<<label<<" = "<<render(id,true)<<";\n";}
    for(size_t i=0;i<roots.size();++i)if(name.at(roots[i])!=labels[i])
      out<<"let "<<labels[i]<<" = $"<<name.at(roots[i])<<";\n";
    out<<"\ncover = ";for(size_t i=0;i<labels.size();++i){if(i)out<<" + ";out<<'$'<<labels[i];}
    out<<";\n";return out.str();
  }
};

//明确分支文件不接受尚待选位置的数字原子、复合底数箭头或 x 假设。
inline void requireExplicit(const Ptr&root){
  std::unordered_set<const Term*>seen;std::function<void(const Ptr&)>visit=[&](const Ptr&u){
    if(!seen.insert(u.get()).second)return;
    if(u->kind==Kind::Atom||u->kind==Kind::Covered||(u->kind==Kind::Arrow&&u->power!=1))
      throw std::runtime_error("[明确分支] 请把数字原子及复合底数箭头写成具体路径，并消去 x 标注");
    for(const auto&v:u->child)visit(v);
  };visit(root);
}
} // namespace explicit_branches
