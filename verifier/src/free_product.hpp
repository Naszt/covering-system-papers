#pragma once
/*
自由满叉树笛卡尔积前端。

这一层不假设坐标来自整环的素理想：
1. 用户直接给出每个坐标的分叉数 p>=2；
2. 列表位置就是坐标身份，所以重复的 p 仍然是不同树；
3. p 无需是素数或素数幂，它只是满树的分叉数。

当前 Tree 用稠密 vector 保存分支，因此单轴暂与整环前端一样限制为 4096。
*/
#include"covering.hpp"

namespace free_product{

struct Axis{
  size_t index=0;
  i8 arity=0;
  std::string id()const{return "free:"+std::to_string(index+1);}
};

struct Space{
  std::vector<Axis>axis;
  std::string source;
};

inline std::string normalize(const std::vector<Axis>&axis){
  std::ostringstream os;
  for(size_t i=0;i<axis.size();++i){if(i)os<<' ';os<<axis[i].arity;}
  return os.str();
}

inline Space parse(std::string source){
  for(char&c:source)if(c==','||c==';')c=' ';
  std::istringstream in(source);std::string token;Space ans;
  while(in>>token){
    if(ans.axis.size()>=256)throw std::runtime_error("[自由模式] 坐标数超过当前上限 256");
    if(token.empty()||!std::all_of(token.begin(),token.end(),[](unsigned char c){return std::isdigit(c);}))
      throw std::runtime_error("[自由模式] 非法分叉数: "+token);
    i8 p=0;
    for(char c:token){
      i8 x=c-'0';
      if(p>(std::numeric_limits<i8>::max()-x)/10)
        throw std::runtime_error("[自由模式] 分叉数溢出: "+token);
      p=p*10+x;
    }
    if(p<2)throw std::runtime_error("[自由模式] 第 "+std::to_string(ans.axis.size()+1)+" 个 p 必须 >= 2");
    if(p>4096)throw std::runtime_error("[自由模式] 第 "+std::to_string(ans.axis.size()+1)+" 个 p 超过当前稠密树上限 4096");
    ans.axis.push_back({ans.axis.size(),p});
  }
  if(ans.axis.empty())throw std::runtime_error("[自由模式] 至少需要一个分叉数");
  ans.source=normalize(ans.axis);return ans;
}

inline bool isPrimePower(i8 n){
  for(i8 p=2;p<=n/p;++p)if(n%p==0){
    while(n%p==0)n/=p;
    return n==1;
  }
  return 1;//素数本身是一次素数幂
}

inline std::string kind(i8 p){
  if(isPrime(p))return "素数";
  if(isPrimePower(p))return "素数幂";
  return "一般合数（非素数幂）";
}

inline Tp fullPartition(const Axis&axis){
  auto tree=std::make_unique<Tree>(axis.arity,0,-1ull,axis.id());
  for(i8 i=0;i<axis.arity;++i)(*tree)[i]=I1{};
  return tree;
}

inline void report(const Space&space){
  std::cout<<"模型: 自由满叉树笛卡尔积\n"
    <<"坐标数: "<<space.axis.size()<<"\n"
    <<"p 列表: "<<space.source<<"\n"
    <<"语义: 每个位置是独立坐标；p 只是分叉数，不假设整环或素理想。\n\n";

  bool all=1;
  for(const auto&axis:space.axis){
    Node u=simplify(fullPartition(axis));
    bool full=std::holds_alternative<I1>(u);all&=full;
    std::cout<<"["<<axis.index+1<<"] TreeId="<<axis.id()
      <<", p="<<axis.arity<<", "<<kind(axis.arity)
      <<", 满分支归约="<<(full?"1":"失败")<<"\n";
  }
  std::cout<<"\n结论: "<<(all?"VALID_FREE_PRODUCT":"INVALID_FREE_PRODUCT")<<"\n";
}

}//namespace free_product

