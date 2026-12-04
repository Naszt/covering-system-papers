#pragma once
/*
各输入语言到有限 Box IR 的唯一入口。

covering.hpp、rings.hpp 和 free_product.hpp 仍保留各自适合人类输入的记号；
它们不再各自决定集合语义，而是先编译到 finite_box::Cover，再交给 MDD。
这样整数、二次整环、多项式环和纯形式坐标共享同一套 contains/measure/full/
counterexample/certificate 实现。
*/
#include"covering.hpp"
#include"rings.hpp"
#include"free_product.hpp"
#include"finite_box.hpp"

namespace box_frontends{

inline size_t addAxis(finite_box::Space&space,const std::string&id,unsigned long long arity){
  auto old=space.by_id.find(id);
  if(old!=space.by_id.end()){
    if(space.axis[old->second].arity!=arity)
      throw std::runtime_error("[Box IR] 同一坐标使用不同分叉数: "+id);
    return old->second;
  }
  size_t ans=space.axis.size();space.by_id[id]=ans;space.axis.push_back({id,arity});return ans;
}

inline finite_box::Cover fromRing(const rings::Result&result){
  finite_box::Cover ans;ans.source=result.source;
  for(const auto&term:result.term)for(const auto&factor:term.factor)
    addAxis(ans.space,factor.axis,factor.arity);
  for(const auto&term:result.term){
    finite_box::Box box;box.label=term.source;
    for(const auto&factor:term.factor){
      finite_box::Prefix prefix;prefix.axis=ans.space.find(factor.axis);prefix.digit=factor.branch;
      if(!prefix.digit.empty())box.prefix.push_back(std::move(prefix));
    }
    std::sort(box.prefix.begin(),box.prefix.end(),[](const auto&a,const auto&b){return a.axis<b.axis;});
    ans.box.push_back(std::move(box));
  }
  return ans;
}

inline finite_box::Cover freeUniverse(const free_product::Space&source){
  finite_box::Cover ans;ans.source=source.source;
  for(const auto&axis:source.axis)addAxis(ans.space,axis.id(),axis.arity);
  ans.box.push_back({{},"universe"});return ans;
}

inline void axes(const Node&u,finite_box::Space&space);
inline void axes(const Tree&tree,finite_box::Space&space){
  if(tree.is_rec)throw std::runtime_error("[Box IR] 递归树需要先提供有限化证书");
  addAxis(space,tree.axis,tree.n);
  for(size_t i=0;i<tree.son.size();++i)axes(tree.son[i],space);
}
inline void axes(const Forest&forest,finite_box::Space&space){
  for(const auto&[n,tree]:forest.son){(void)n;axes(*tree,space);}
}
inline void axes(const Node&u,finite_box::Space&space){
  if(auto tree=std::get_if<Tp>(&u))axes(**tree,space);
  else if(auto forest=std::get_if<Fp>(&u))axes(**forest,space);
}

inline void boxes(const Node&u,const finite_box::Space&space,
  std::vector<std::vector<unsigned long long>>prefix,std::vector<finite_box::Box>&ans);
inline void boxes(const Tree&tree,const finite_box::Space&space,
  std::vector<std::vector<unsigned long long>>prefix,std::vector<finite_box::Box>&ans){
  if(tree.is_rec)throw std::runtime_error("[Box IR] 递归树需要先提供有限化证书");
  size_t axis=space.find(tree.axis);
  for(size_t i=0;i<tree.son.size();++i){
    auto next=prefix;next[axis].push_back(i);boxes(tree.son[i],space,std::move(next),ans);
  }
}
inline void boxes(const Forest&forest,const finite_box::Space&space,
  std::vector<std::vector<unsigned long long>>prefix,std::vector<finite_box::Box>&ans){
  for(const auto&[n,tree]:forest.son){(void)n;boxes(*tree,space,prefix,ans);}
}
inline void boxes(const Node&u,const finite_box::Space&space,
  std::vector<std::vector<unsigned long long>>prefix,std::vector<finite_box::Box>&ans){
  if(std::holds_alternative<I0>(u))return;
  if(std::holds_alternative<I1>(u)){
    finite_box::Box box;
    for(size_t axis=0;axis<prefix.size();++axis)if(!prefix[axis].empty())
      box.prefix.push_back({axis,std::move(prefix[axis])});
    ans.push_back(std::move(box));return;
  }
  if(auto tree=std::get_if<Tp>(&u))boxes(**tree,space,std::move(prefix),ans);
  else boxes(**std::get_if<Fp>(&u),space,std::move(prefix),ans);
}

inline finite_box::Cover fromFinite(const Forest&forest,const std::string&source=""){
  finite_box::Cover ans;ans.source=source;axes(forest,ans.space);
  std::vector<std::vector<unsigned long long>>prefix(ans.space.axis.size());
  boxes(forest,ans.space,std::move(prefix),ans.box);
  return ans;
}

}//namespace box_frontends
