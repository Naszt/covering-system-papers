#pragma once
#include "construction_frontend.hpp"

//按 Nielsen 各节的目标洞播种位置。这是候选位置表，不能替代覆盖检验。
//数字模板在 drop/shift 完成之后才定位，避免改变这些模板变换的含义。
namespace paper40_branches {
using namespace construction_frontend;
struct Context {
  std::map<i8,std::vector<i8>> atom,arrow;
  bool single_three_second=false,single_289_last=false,single_361_last=false;
  bool single_25_last=false,single_49_last=false;
};
inline std::vector<i8> bits(const std::string&s){std::vector<i8>w;
  for(char c:s)w.push_back(c-'0');return w;}
inline Context binary(std::string hole){Context c;i8 modulus=2;
  for(size_t depth=1;depth<=6;++depth,modulus*=2){
    std::string w=hole.substr(0,depth);while(w.size()<depth)w+='0';
    c.atom[modulus]=bits(w);w.pop_back();c.arrow[modulus]=bits(w);
  }return c;
}
inline Context twins(){auto c=binary("11110");
  c.atom[16]=bits("1110");c.arrow[32]=bits("1110");
  c.atom[3]={1};c.atom[5]={3};c.atom[7]={1};
  c.arrow[9]={1};c.arrow[25]={0};c.single_three_second=true;return c;
}
inline Context context(const std::string&label){
  Context c;
  if(label=="S45"||label=="S46"){
    c=binary(label=="S45"?"00":"01");
    c.atom[3]={0};c.atom[9]={2,0};c.atom[27]={2,0,0};
    c.arrow[27]={2,0};c.arrow[81]={2,0,0};c.single_three_second=true;
  }else if(label=="S47"||label=="S413"||label=="S414"||label=="S418"||label=="S422"||label=="S423"){
    c=twins();i8 branch=label=="S414"||label=="S418"?1:0;
    c.atom[17]={branch};c.arrow[289]={branch};c.single_289_last=true;
    if(label=="S47"){c.arrow[289]={16};c.single_289_last=false;}
    if(label=="S422")c.atom[41]={39};
    if(label=="S423"){c.atom[5]={0};c.atom[7]={1};c.arrow[49]={1};}
  }else if(label=="S48"||label=="S415"||label=="S49"){
    c=binary(label=="S49"?"010":"00");c.atom[3]={1};c.arrow[9]={1};
    c.atom[19]={17};c.arrow[361]={17};
    if(label=="S48"){c.arrow[361]={18};c.single_361_last=true;}
  }else if(label=="S410"||label=="S411"){
    c=binary(label=="S410"?"100":"101");c.atom[7]={0};c.arrow[49]={0};c.single_49_last=true;
  }else if(label=="S412"||label=="S416"||label=="S417"||label=="S421"){
    c=binary("00");c.atom[3]={2};c.atom[9]={2,1};c.arrow[27]={2,1};
  }else if(label=="S419"){
    c=binary("110");c.atom[3]={1};c.arrow[9]={1};c.atom[5]={2};c.arrow[25]={2};
    c.single_three_second=true;
    c.single_25_last=true;
  }
  return c;
}
inline void assign(const Ptr&root,const Context&c,BranchPlacement&placement){
  std::unordered_set<const Term*>seen;
  std::function<void(const Ptr&)>visit=[&](const Ptr&u){
    if(!seen.insert(u.get()).second)return;
    if(u->kind==Kind::Covered)return; // 注解不是新增类，不参与代表元搜索。
    if(u->kind==Kind::Atom){auto p=defaultPlacement(u.get());size_t at=0;i8 n=u->value;
      auto factor=[&](i8 q,size_t exponent,i8 power){
        if(auto found=c.atom.find(power);found!=c.atom.end()){
          if(found->second.size()!=exponent)throw std::runtime_error("[paper40] 原子前缀长度错误");
          for(size_t i=0;i<exponent;++i)p[at+i]=found->second[exponent-1-i];}
        at+=exponent;(void)q;
      };
      for(i8 q=2;q<=n/q;++q)if(n%q==0){size_t e=0;i8 power=1;
        while(n%q==0)n/=q,++e,power*=q;factor(q,e,power);}
      if(n>1)factor(n,1,n);placement[u.get()]=std::move(p);
    }else if(u->kind==Kind::Arrow&&!u->fixed_placement){auto p=defaultPlacement(u.get());
      if(auto found=c.arrow.find(u->value);found!=c.arrow.end()){
        if(found->second.size()!=u->power-1)throw std::runtime_error("[paper40] 箭头前缀长度错误");
        for(size_t i=0;i<found->second.size();++i)p[u->prime+i]=found->second[found->second.size()-1-i];}
      if(c.single_three_second&&u->prime==3&&u->child.size()==1)std::swap(p[0],p[1]);
      if(c.single_289_last&&u->value==289&&u->child.size()==1)std::swap(p[0],p[15]);
      if(c.single_361_last&&u->value==361&&u->child.size()==1)std::swap(p[0],p[17]);
      if(c.single_25_last&&u->value==25&&u->child.size()==1)std::swap(p[0],p[3]);
      if(c.single_49_last&&u->value==49&&u->child.size()==1)std::swap(p[0],p[5]);
      placement[u.get()]=std::move(p);
    }
    for(const auto&v:u->child)visit(v);
  };visit(root);
}
inline std::vector<BranchPlacement> assign(
    const std::vector<Ptr>&part,const std::vector<std::string>&labels){
  if(part.size()!=labels.size())throw std::runtime_error("[paper40] 顶层名称数量不匹配");
  std::vector<BranchPlacement>placement(part.size());
  for(size_t i=0;i<part.size();++i){
    if(labels[i]=="S420"){
      if(part[i]->kind!=Kind::Sum||part[i]->child.size()!=4)
        throw std::runtime_error("[paper40] §4.20 需要四个分别定位的子式");
      for(size_t k=0;k<4;++k){auto c=binary("10");i8 d=k==3?1:k;
        c.atom[3]={d};c.arrow[9]={d};c.atom[5]={k==3?2u:1u};
        c.arrow[25]=c.atom[5];c.atom[7]={5};c.arrow[49]={5};
        assign(part[i]->child[k],c,placement[i]);}
    }else assign(part[i],context(labels[i]),placement[i]);
  }return placement;
}
} // namespace paper40_branches
