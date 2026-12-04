#pragma once
/*
共享递归分配格。

它与 covering.hpp 的 plus 使用同一组恒等式，只把独占 unique_ptr 改成稳定
NodeId，并给 make/plus/graft 加上 hash-cons 与缓存。递归树不真的保存自指针：
pos 分支仍表示“回到当前节点”，所以有限 DAG 就能表示无限正则树。
*/
#include"covering.hpp"

namespace regular_lattice{

using Id=uint32_t;
enum class Kind:uint8_t{Zero,One,Tree,Union};

struct Node{
  Kind kind=Kind::Zero;i8 arity=0,pos=0;bool recursive=0;std::string axis;
  std::vector<Id>child;
};

struct TreeKey{
  i8 arity=0,pos=0;bool recursive=0;std::string axis;std::vector<Id>child;
  bool operator<(const TreeKey&b)const{
    return std::tie(axis,arity,recursive,pos,child)<std::tie(b.axis,b.arity,b.recursive,b.pos,b.child);
  }
};

struct PairKey{
  Id a=0,b=0;
  bool operator==(const PairKey&)const=default;
};
struct PairHash{size_t operator()(const PairKey&x)const{return (size_t)x.a*1000003ull^x.b;}};

class Manager{
private:
  std::vector<Node>node_{{Kind::Zero,0,0,0,"",{}},{Kind::One,0,0,0,"",{}}};
  std::map<TreeKey,Id>tree_unique_;
  std::map<std::vector<Id>,Id>union_unique_;
  std::unordered_map<PairKey,Id,PairHash>plus_cache_,graft_cache_;
  std::unordered_set<PairKey,PairHash>plus_active_;size_t plus_cycle_fallbacks_=0;
  std::unordered_map<PairKey,Id,PairHash>sub_cache_[2];

  Id subTree(std::string axis,i8 arity,bool recursive,i8 pos,std::vector<Id>child,
    bool finite_exit){
    if(recursive&&finite_exit){
      std::vector<Id>live;for(i8 i=0;i<arity;++i)if(i!=pos)live.push_back(child[i]);
      if(!live.empty()&&std::all_of(live.begin()+1,live.end(),[&](Id x){return x==live[0];}))
        return live[0];
    }
    return tree(std::move(axis),arity,recursive,pos,std::move(child));
  }

  Id plusTree(Id a,Id b){
    //递归调用会向 node_ 追加节点，不能跨调用保存 vector 元素的引用。
    Node A=node_.at(a),B=node_.at(b);
    bool same=A.axis==B.axis&&A.arity==B.arity;
    if(same&&A.recursive==B.recursive&&A.pos==B.pos){
      std::vector<Id>child(A.arity,0);
      for(i8 i=0;i<A.arity;++i)if(!A.recursive||i!=A.pos)
        child[i]=plus(A.child[i],B.child[i]);
      return tree(A.axis,A.arity,A.recursive,A.pos,std::move(child));
    }
    if(same&&A.recursive!=B.recursive){
      Id rec=A.recursive?a:b,plain=A.recursive?b:a;Node R=node_[rec],P=node_[plain];
      std::vector<Id>child(R.arity,0);
      for(i8 i=0;i<R.arity;++i)
        child[i]=i==R.pos?plus(rec,P.child[i]):plus(R.child[i],P.child[i]);
      return tree(R.axis,R.arity,0,R.arity-1,std::move(child));
    }
    //根坐标不同但深处可能再次出现同一坐标；强行分配会把后者错误地
    //当成已经消费过一位。保留显式 Union 才保持两个项各自从深度0开始。
    return unite({a,b});
  }

public:
  Id zero()const{return 0;}Id one()const{return 1;}
  const Node&operator[](Id id)const{return node_.at(id);}
  size_t nodes()const{return node_.size();}
  size_t cachedPlus()const{return plus_cache_.size();}
  size_t cachedSub()const{return sub_cache_[0].size()+sub_cache_[1].size();}
  size_t plusCycleFallbacks()const{return plus_cycle_fallbacks_;}

  /*
  均匀乘积测度的一阶并集上界。普通 p 叉树取孩子平均；递归 p↑ 的回边
  满足 m=(m+sum exit)/(p)，所以取 sum exit/(p-1)。Union 的子项未必
  不交，故只用 min(1,sum)；这个值适合搜索导航，最终真假仍由 plus/sub 判定。
  */
  long double massUpper(Id root)const{
    std::unordered_map<Id,long double>memo;
    std::function<long double(Id)>visit=[&](Id id)->long double{
      if(id<=1)return (long double)id;
      if(auto found=memo.find(id);found!=memo.end())return found->second;
      const Node&u=node_[id];long double answer=0;
      for(Id child:u.child)answer+=visit(child);
      if(u.kind==Kind::Tree)answer/=u.recursive?u.arity-1:u.arity;
      else answer=std::min(1.L,answer);
      memo.emplace(id,answer);return answer;
    };
    return visit(root);
  }

  /*
  同时重标某一坐标的全部分支。permutation[旧编号]=新编号；递归回边也随之
  移动。这给出一类很便宜的代表元规范化试探，且不改变任何模深度支持。
  */
  Id permuteBranches(Id root,const std::string&axis,i8 arity,
    const std::vector<i8>&permutation){
    if(permutation.size()!=arity)throw std::runtime_error("[regular_lattice] 置换长度错误");
    std::vector<bool>used(arity);for(i8 value:permutation){
      if(value>=arity||used[value])
        throw std::runtime_error("[regular_lattice] 非法分支置换");
      used[value]=true;
    }
    std::unordered_map<Id,Id>memo;
    std::function<Id(Id)>visit=[&](Id id)->Id{
      if(id<=1)return id;
      if(auto found=memo.find(id);found!=memo.end())return found->second;
      Node u=node_.at(id);Id answer=0;
      if(u.kind==Kind::Union){std::vector<Id>term;term.reserve(u.child.size());
        for(Id child:u.child)term.push_back(visit(child));
        answer=unite(std::move(term));
      }else if(u.kind==Kind::Tree){std::vector<Id>child(u.arity,0);i8 pos=u.pos;
        if(u.axis==axis&&u.arity==arity){
          for(i8 i=0;i<u.arity;++i)if(!u.recursive||i!=u.pos)
            child[permutation[i]]=visit(u.child[i]);
          if(u.recursive)pos=permutation[u.pos];
        }else for(i8 i=0;i<u.arity;++i)if(!u.recursive||i!=u.pos)
          child[i]=visit(u.child[i]);
        answer=tree(u.axis,u.arity,u.recursive,pos,std::move(child));
      }else answer=u.kind==Kind::One?1:0;
      memo.emplace(id,answer);return answer;
    };
    return visit(root);
  }

  /*
  只重标某坐标的第 depth 层。递归节点在到达该层以前要展开一次；目标层
  的递归出口则接回未变换的原节点，所以更深数码保持原样。
  */
  Id permuteBranchesAtDepth(Id root,const std::string&axis,i8 arity,size_t target_depth,
    const std::vector<i8>&permutation){
    if(permutation.size()!=arity)throw std::runtime_error("[regular_lattice] 置换长度错误");
    std::vector<bool>used(arity);for(i8 value:permutation){
      if(value>=arity||used[value])throw std::runtime_error("[regular_lattice] 非法分支置换");
      used[value]=true;
    }
    std::map<std::pair<Id,size_t>,Id>memo;
    std::function<Id(Id,size_t)>visit=[&](Id id,size_t depth)->Id{
      if(id<=1||depth>target_depth)return id;
      auto key=std::pair{id,depth};if(auto found=memo.find(key);found!=memo.end())return found->second;
      Node u=node_.at(id);Id answer=0;
      if(u.kind==Kind::Union){std::vector<Id>term;term.reserve(u.child.size());
        for(Id child:u.child)term.push_back(visit(child,depth));
        answer=unite(std::move(term));
      }else if(u.kind==Kind::Tree&&u.axis==axis&&u.arity==arity){
        std::vector<Id>child(u.arity,0);
        for(i8 old=0;old<u.arity;++old){Id source=u.recursive&&old==u.pos?id:u.child[old];
          i8 now=depth==target_depth?permutation[old]:old;
          child[now]=visit(source,depth+1);}
        //递归出口已经显式接回更深状态；本层本身不再自指。
        answer=tree(u.axis,u.arity,0,u.arity-1,std::move(child));
      }else if(u.kind==Kind::Tree){std::vector<Id>child(u.arity,0);
        for(i8 i=0;i<u.arity;++i)if(!u.recursive||i!=u.pos)
          child[i]=visit(u.child[i],depth);
        answer=tree(u.axis,u.arity,u.recursive,u.pos,std::move(child));
      }else answer=u.kind==Kind::One?1:0;
      memo.emplace(key,answer);return answer;
    };
    return visit(root,0);
  }

  Id tree(std::string axis,i8 arity,bool recursive,i8 pos,std::vector<Id>child){
    if(child.size()!=arity)throw std::runtime_error("[regular_lattice] 分支数不匹配");
    std::vector<Id>live;for(i8 i=0;i<arity;++i)if(!recursive||i!=pos)live.push_back(child[i]);
    if(live.empty())return 0;
    if(recursive){
      if(std::all_of(live.begin(),live.end(),[](Id x){return x==1;}))return 1;
      if(std::all_of(live.begin(),live.end(),[](Id x){return x==0;}))return 0;
    }else if(std::all_of(live.begin()+1,live.end(),[&](Id x){return x==live[0];}))return live[0];
    if(recursive)child[pos]=0;
    TreeKey key{arity,pos,recursive,std::move(axis),std::move(child)};
    if(auto i=tree_unique_.find(key);i!=tree_unique_.end())return i->second;
    Id id=(Id)node_.size();node_.push_back({Kind::Tree,key.arity,key.pos,key.recursive,key.axis,key.child});
    tree_unique_.emplace(std::move(key),id);return id;
  }

  Id unite(std::vector<Id>term){
    std::vector<Id>flat;
    for(Id id:term){
      if(id==1)return 1;
      if(!id)continue;
      const Node&u=node_[id];
      if(u.kind==Kind::Union)flat.insert(flat.end(),u.child.begin(),u.child.end());
      else flat.push_back(id);
    }
    std::sort(flat.begin(),flat.end());flat.erase(std::unique(flat.begin(),flat.end()),flat.end());
    if(flat.empty())return 0;
    if(flat.size()==1)return flat[0];
    if(auto i=union_unique_.find(flat);i!=union_unique_.end())return i->second;
    Id id=(Id)node_.size();node_.push_back({Kind::Union,0,0,0,"",flat});
    union_unique_.emplace(std::move(flat),id);return id;
  }

  Id plus(Id a,Id b){
    if(a==1||b==1)return 1;
    if(!a)return b;
    if(!b)return a;
    if(a==b)return a;
    if(a>b)std::swap(a,b);
    PairKey key{a,b};if(auto i=plus_cache_.find(key);i!=plus_cache_.end())return i->second;
    //交错坐标上的递归树可能在分配展开中回到同一个 (a,b)。此时直接保留
    //显式并节点仍是精确的 A∪B，只是不继续做会循环的规范化。
    if(!plus_active_.insert(key).second){++plus_cycle_fallbacks_;return unite({a,b});}
    Node A=node_[a],B=node_[b];Id answer=0;
    try{
      if(A.kind==Kind::Union){answer=b;for(Id x:A.child)answer=plus(answer,x);}
      else if(B.kind==Kind::Union){answer=a;for(Id x:B.child)answer=plus(answer,x);}
      else answer=plusTree(a,b);
    }catch(...){plus_active_.erase(key);throw;}
    plus_active_.erase(key);
    plus_cache_[key]=answer;return answer;
  }

  Id graft(Id shape,Id leaf){
    if(!shape||!leaf)return 0;
    if(shape==1)return leaf;
    if(leaf==1)return shape;
    PairKey key{shape,leaf};if(auto i=graft_cache_.find(key);i!=graft_cache_.end())return i->second;
    Node u=node_[shape];Id answer=0;
    if(u.kind==Kind::Union){std::vector<Id>part;for(Id x:u.child)part.push_back(graft(x,leaf));answer=unite(std::move(part));}
    else{
      std::vector<Id>child(u.arity,0);
      for(i8 i=0;i<u.arity;++i)if(!u.recursive||i!=u.pos)child[i]=graft(u.child[i],leaf);
      answer=tree(u.axis,u.arity,u.recursive,u.pos,std::move(child));
    }
    graft_cache_[key]=answer;return answer;
  }

  Id subtract(Id a,Id b,bool finite_exit=0){
    if(!a||b==1||a==b)return 0;
    if(!b)return a;
    PairKey key{a,b};auto&cache=sub_cache_[finite_exit];
    if(auto i=cache.find(key);i!=cache.end())return i->second;
    Node A=node_[a],B=node_[b];Id answer=0;
    if(B.kind==Kind::Union){
      answer=a;for(Id x:B.child)answer=subtract(answer,x,finite_exit);
    }else if(A.kind==Kind::Union){
      answer=0;for(Id x:A.child)answer=plus(answer,subtract(x,b,finite_exit));
    }else if(A.kind==Kind::One){
      if(B.recursive&&!finite_exit)
        throw std::runtime_error("[regular_lattice::sub] 递归补集需要有限退出证书");
      std::vector<Id>child(B.arity,0);
      for(i8 i=0;i<B.arity;++i)if(!B.recursive||i!=B.pos)
        child[i]=subtract(1,B.child[i],finite_exit);
      answer=subTree(B.axis,B.arity,B.recursive,B.pos,std::move(child),finite_exit);
    }else{
      bool same=A.axis==B.axis&&A.arity==B.arity;
      if(same&&A.recursive==B.recursive&&A.pos==B.pos){
        std::vector<Id>child(A.arity,0);
        for(i8 i=0;i<A.arity;++i)if(!A.recursive||i!=A.pos)
          child[i]=subtract(A.child[i],B.child[i],finite_exit);
        answer=subTree(A.axis,A.arity,A.recursive,A.pos,std::move(child),finite_exit);
      }else if(same){
        //递归/普通或不同回边位置：双方都只展开一层。回边一侧仍引用原
        //NodeId，另一侧已经进入真子节点，因此递归参数严格变小。
        std::vector<Id>child(A.arity,0);
        for(i8 i=0;i<A.arity;++i){
          Id left=A.recursive&&i==A.pos?a:A.child[i];
          Id right=B.recursive&&i==B.pos?b:B.child[i];
          child[i]=subtract(left,right,finite_exit);
        }
        answer=tree(A.axis,A.arity,0,A.arity-1,std::move(child));
      }else{
        if(B.recursive&&!finite_exit)
          throw std::runtime_error("[regular_lattice::sub] 递归补集需要有限退出证书");
        std::vector<Id>child(B.arity,0);
        for(i8 i=0;i<B.arity;++i)if(!B.recursive||i!=B.pos)
          child[i]=subtract(a,B.child[i],finite_exit);
        answer=subTree(B.axis,B.arity,B.recursive,B.pos,std::move(child),finite_exit);
      }
    }
    cache[key]=answer;return answer;
  }

  /*
  固定某个坐标的第一层分支。它是分配格上的余因子（cofactor）：
  对并集逐项限制，对其他坐标递归下推，遇到目标树则只取选定的孩子。
  递归分支被选中时仍是原树本身。这个操作让外层代表元指派可以
  按真正的局部 plus/sub 代价求解，而不必为每条边重建整张树。
  */
  Id restrictBranch(Id root,const std::string&axis,i8 arity,i8 branch){
    if(branch>=arity)
      throw std::runtime_error("[regular_lattice] 限制分支越界");
    std::unordered_map<Id,Id>memo;
    std::function<Id(Id)>visit=[&](Id id)->Id{
      if(id<=1)return id;
      if(auto found=memo.find(id);found!=memo.end())return found->second;
      Node u=node_.at(id);Id answer=0;
      if(u.kind==Kind::Union){
        std::vector<Id>term;term.reserve(u.child.size());
        for(Id child:u.child)term.push_back(visit(child));
        answer=unite(std::move(term));
      }else if(u.kind==Kind::Tree&&u.axis==axis&&u.arity==arity){
        answer=u.recursive&&branch==u.pos?id:u.child[branch];
      }else if(u.kind==Kind::Tree){
        std::vector<Id>child(u.arity,0);
        for(i8 i=0;i<u.arity;++i)if(!u.recursive||i!=u.pos)
          child[i]=visit(u.child[i]);
        answer=tree(u.axis,u.arity,u.recursive,u.pos,std::move(child));
      }else answer=u.kind==Kind::One?1:0;
      memo.emplace(id,answer);return answer;
    };
    return visit(root);
  }
};

struct PadicPoint{
  uint64_t seed=0;bool random_tail=1;
  std::vector<std::pair<i8,std::vector<i8>>>prefix;

  static uint64_t mix(uint64_t x){
    x+=0x9e3779b97f4a7c15ULL;
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x=(x^(x>>27))*0x94d049bb133111ebULL;
    return x^(x>>31);
  }
  i8 digit(i8 q,size_t depth)const{
    for(const auto&[axis,word]:prefix)if(axis==q&&depth<word.size())return word[depth];
    if(!random_tail)return 0;
    uint64_t x=mix(seed+0x632be59bd9b4e019ULL*(q+1));
    return (i8)(mix(x+0x8cb92baa3f3d8dd7ULL*(depth+1))%q);
  }
  void set(i8 q,size_t depth,i8 value){
    for(auto&[axis,word]:prefix)if(axis==q){
      if(word.size()<=depth)word.resize(depth+1);
      word[depth]=value;return;
    }
    std::vector<i8>word(depth+1);word[depth]=value;prefix.push_back({q,std::move(word)});
  }
  void prepend(i8 q,i8 value){
    for(auto&[axis,word]:prefix)if(axis==q){word.insert(word.begin(),value);return;}
    prefix.push_back({q,{value}});
  }
};

inline bool containsPoint(const Manager&manager,Id root,const PadicPoint&point){
  std::array<uint16_t,128>depth{};
  std::function<bool(Id)>visit=[&](Id id){
    if(id<=1)return id==1;
    const Node&u=manager[id];
    if(u.kind==Kind::Union){auto saved=depth;for(Id child:u.child){depth=saved;
        if(visit(child))return true;}depth=saved;return false;}
    i8 q=0;try{q=std::stoull(u.axis);}catch(...){return false;}
    if(q>=depth.size()||q!=u.arity)return false;
    i8 branch=point.digit(q,depth[q]);
    while(u.recursive&&branch==u.pos){if(++depth[q]>=512)return false;
      branch=point.digit(q,depth[q]);}
    ++depth[q];return visit(u.child[branch]);
  };
  return visit(root);
}

//从非空正则格中取一个具体 p 进点。递归节点直接选择一个有限出口；
//叶后的未写数码补 0。返回值还会由 containsPoint 自检。
inline PadicPoint witnessPoint(const Manager&manager,Id root){
  if(!root)throw std::runtime_error("[regular_lattice] 空集没有见证点");
  PadicPoint answer;answer.random_tail=0;std::array<uint16_t,128>depth{};
  std::function<bool(Id)>visit=[&](Id id){
    if(id==1)return true;
    if(!id)return false;
    const Node&u=manager[id];
    if(u.kind==Kind::Union){for(Id child:u.child){auto old=answer;auto saved=depth;
        if(visit(child))return true;
        answer=std::move(old);depth=saved;}return false;}
    i8 q=0;try{q=std::stoull(u.axis);}catch(...){return false;}
    if(q>=depth.size()||q!=u.arity)return false;
    for(i8 branch=0;branch<u.arity;++branch){if(u.recursive&&branch==u.pos)continue;
      if(!u.child[branch])continue;
      auto old=answer;auto saved=depth;
      answer.set(q,depth[q],branch);++depth[q];
      if(visit(u.child[branch]))return true;
      answer=std::move(old);depth=saved;
    }
    return false;
  };
  if(!visit(root)||!containsPoint(manager,root,answer))
    throw std::runtime_error("[regular_lattice] 无法提取余量见证点");
  return answer;
}

struct CoverageAudit{
  bool full=0;size_t states=0,cofactors=0;PadicPoint witness;
};

struct ContainmentAudit{
  bool contained=0;size_t states=0,cofactors=0;PadicPoint witness;
};

/*
精确的全集判定不把不同坐标的根节点相互分配。状态是一组并项；选择一个
当前坐标数码后，对所有并项同时取余因子。递归状态再次出现时采用最大不动点，
对应程序其余部分已经声明的 finite-exit/统一收尾语义。
*/
class CoverageSolver{
  Manager&manager_;size_t state_limit_;
  struct Memo{uint8_t status=0;PadicPoint witness;}; //1=active, 2=true, 3=false
  std::map<std::vector<Id>,Memo>memo_;
  std::map<std::tuple<Id,std::string,i8>,Id>cofactor_;

  std::pair<bool,std::vector<Id>>normalize(std::vector<Id>term){
    std::vector<Id>flat;
    while(!term.empty()){Id id=term.back();term.pop_back();if(!id)continue;
      if(id==1)return {true,{}};
      const Node&u=manager_[id];
      if(u.kind==Kind::Union)term.insert(term.end(),u.child.begin(),u.child.end());
      else flat.push_back(id);
    }
    std::sort(flat.begin(),flat.end());flat.erase(std::unique(flat.begin(),flat.end()),flat.end());
    return {false,std::move(flat)};
  }
  Id cofactor(Id id,const std::string&axis,i8 arity,i8 branch){
    auto key=std::tuple{id,axis,branch};if(auto old=cofactor_.find(key);old!=cofactor_.end())
      return old->second;
    Id answer=manager_.restrictBranch(id,axis,arity,branch);
    cofactor_.emplace(std::move(key),answer);return answer;
  }
  bool solve(std::vector<Id>term,PadicPoint&witness){
    auto [one,state]=normalize(std::move(term));if(one)return true;
    if(state.empty()){witness.random_tail=0;return false;}
    if(auto old=memo_.find(state);old!=memo_.end()){
      if(old->second.status<=2)return true;
      witness=old->second.witness;return false;
    }
    if(memo_.size()>=state_limit_)throw std::runtime_error("[coverage] 状态上限");
    memo_[state].status=1;
    std::string axis; i8 arity=0;
    for(Id id:state){const Node&u=manager_[id];if(u.kind!=Kind::Tree)continue;
      if(axis.empty()||std::tie(u.arity,u.axis)<std::tie(arity,axis))
        axis=u.axis,arity=u.arity;}
    if(axis.empty())throw std::runtime_error("[coverage] 非终端状态没有树根");
    for(i8 branch=0;branch<arity;++branch){std::vector<Id>next;next.reserve(state.size());
      for(Id id:state)next.push_back(cofactor(id,axis,arity,branch));
      PadicPoint child;if(!solve(std::move(next),child)){
        child.prepend(std::stoull(axis),branch);auto&entry=memo_[state];
        entry.status=3;entry.witness=child;witness=std::move(child);return false;}
    }
    memo_[state].status=2;return true;
  }
public:
  explicit CoverageSolver(Manager&manager,size_t state_limit=2000000):
    manager_(manager),state_limit_(state_limit){}
  CoverageAudit audit(std::vector<Id>term){CoverageAudit answer;
    answer.full=solve(term,answer.witness);answer.states=memo_.size();
    answer.cofactors=cofactor_.size();
    if(!answer.full){for(Id id:term)if(containsPoint(manager_,id,answer.witness))
        throw std::runtime_error("[coverage] 反例点自检失败");}
    return answer;
  }
};

/*
精确判定 D 包含于 C。与先构造补集再做 plus 相比，这个裁判只同步限制
两边的余因子，因此不同坐标无需相互分配，也不会发生递归深度错位。
状态回到自身时同样取最大不动点，对应本文统一的有限退出语义。
*/
class ContainmentSolver{
  Manager&manager_;size_t state_limit_;uint64_t branch_salt_;
  using State=std::pair<std::vector<Id>,std::vector<Id>>;
  struct Memo{uint8_t status=0;PadicPoint witness;}; //1=active, 2=true, 3=false
  std::map<State,Memo>memo_;
  std::map<std::tuple<Id,std::string,i8>,Id>cofactor_;

  std::pair<bool,std::vector<Id>>normalize(std::vector<Id>term){
    std::vector<Id>flat;
    while(!term.empty()){Id id=term.back();term.pop_back();if(!id)continue;
      if(id==1)return {true,{}};
      const Node&u=manager_[id];
      if(u.kind==Kind::Union)term.insert(term.end(),u.child.begin(),u.child.end());
      else flat.push_back(id);
    }
    std::sort(flat.begin(),flat.end());flat.erase(std::unique(flat.begin(),flat.end()),flat.end());
    return {false,std::move(flat)};
  }
  Id cofactor(Id id,const std::string&axis,i8 arity,i8 branch){
    auto key=std::tuple{id,axis,branch};if(auto old=cofactor_.find(key);old!=cofactor_.end())
      return old->second;
    Id answer=manager_.restrictBranch(id,axis,arity,branch);
    cofactor_.emplace(std::move(key),answer);return answer;
  }
  bool solve(std::vector<Id>domain,std::vector<Id>cover,PadicPoint&witness){
    auto [domain_one,D]=normalize(std::move(domain));
    auto [cover_one,C]=normalize(std::move(cover));
    if(!domain_one&&D.empty())return true;
    if(cover_one)return true;
    //D 中每个并项已经原样出现在 C 中时，不必继续展开坐标。
    if(!domain_one&&std::includes(C.begin(),C.end(),D.begin(),D.end()))return true;
    State state{{},std::move(C)};if(domain_one)state.first.push_back(1);
    else state.first=std::move(D);
    if(auto old=memo_.find(state);old!=memo_.end()){
      if(old->second.status<=2)return true;
      witness=old->second.witness;return false;
    }
    if(memo_.size()>=state_limit_)throw std::runtime_error("[containment] 状态上限");
    memo_[state].status=1;
    if(state.second.empty()){
      Id remaining=manager_.unite(state.first);witness=witnessPoint(manager_,remaining);
      auto&entry=memo_[state];entry.status=3;entry.witness=witness;return false;
    }
    std::string axis;i8 arity=0;
    auto choose=[&](const std::vector<Id>&side){for(Id id:side){const Node&u=manager_[id];
      if(u.kind!=Kind::Tree)continue;
      if(axis.empty()||std::tie(u.arity,u.axis)<std::tie(arity,axis))
        axis=u.axis,arity=u.arity;}};
    //先限制待证明区域自己的坐标，避免在区域外的低素数回环上分支。
    choose(state.first);if(axis.empty())choose(state.second);
    if(axis.empty())throw std::runtime_error("[containment] 非终端状态没有树根");
    i8 offset=(i8)(branch_salt_%arity);
    for(i8 step=0;step<arity;++step){i8 branch=(offset+step)%arity;
      std::vector<Id>nextD,nextC;
      nextD.reserve(state.first.size());nextC.reserve(state.second.size());
      for(Id id:state.first)nextD.push_back(cofactor(id,axis,arity,branch));
      for(Id id:state.second)nextC.push_back(cofactor(id,axis,arity,branch));
      PadicPoint child;if(!solve(std::move(nextD),std::move(nextC),child)){
        child.prepend(std::stoull(axis),branch);auto&entry=memo_[state];
        entry.status=3;entry.witness=child;witness=std::move(child);return false;}
    }
    memo_[state].status=2;return true;
  }
public:
  explicit ContainmentSolver(Manager&manager,size_t state_limit=2000000,
    uint64_t branch_salt=0):manager_(manager),state_limit_(state_limit),
    branch_salt_(branch_salt){}
  //搜索会连续审核许多相近候选。余因子只由不可变格节点决定，可以长期
  //复用；状态证明则会无限增长，定期忘掉它们即可限制工作集而不改语义。
  void clearStates(){memo_.clear();}
  ContainmentAudit audit(std::vector<Id>domain,std::vector<Id>cover,
    bool self_check=true){
    ContainmentAudit answer;auto originalD=domain,originalC=cover;
    answer.contained=solve(std::move(domain),std::move(cover),answer.witness);
    answer.states=memo_.size();answer.cofactors=cofactor_.size();
    if(self_check&&!answer.contained){bool inD=false,inC=false;
      for(Id id:originalD)inD|=containsPoint(manager_,id,answer.witness);
      for(Id id:originalC)inC|=containsPoint(manager_,id,answer.witness);
      if(!inD||inC)throw std::runtime_error("[containment] 反例点自检失败");}
    return answer;
  }
};

struct ContainmentMassAudit{
  long double mass=0;size_t states=0,cofactors=0,iterations=0;
};

/*
搜索势能 mu(D-C)。先建立与精确包含裁判相同的余因子状态图，再解
mu(S)=平均 mu(S|digit)；0/1 终端分别是空差集和整个空间。浮点数只用于
给候选排序，任何“为零”结论仍必须交给 ContainmentSolver 复核。
*/
class ContainmentMassSolver{
  Manager&manager_;size_t state_limit_;
  using State=std::pair<std::vector<Id>,std::vector<Id>>;
  struct Equation{i8 arity=0;std::vector<int32_t>child;}; //-1=0, -2=1
  std::map<State,size_t>index_;std::vector<Equation>equation_;
  std::map<std::tuple<Id,std::string,i8>,Id>cofactor_;

  std::pair<bool,std::vector<Id>>normalize(std::vector<Id>term){
    std::vector<Id>flat;
    while(!term.empty()){Id id=term.back();term.pop_back();if(!id)continue;
      if(id==1)return {true,{}};
      const Node&u=manager_[id];
      if(u.kind==Kind::Union)term.insert(term.end(),u.child.begin(),u.child.end());
      else flat.push_back(id);
    }
    std::sort(flat.begin(),flat.end());flat.erase(std::unique(flat.begin(),flat.end()),flat.end());
    return {false,std::move(flat)};
  }
  Id cofactor(Id id,const std::string&axis,i8 arity,i8 branch){
    auto key=std::tuple{id,axis,branch};if(auto old=cofactor_.find(key);old!=cofactor_.end())
      return old->second;
    Id answer=manager_.restrictBranch(id,axis,arity,branch);
    cofactor_.emplace(std::move(key),answer);return answer;
  }
  int32_t build(std::vector<Id>domain,std::vector<Id>cover){
    auto [domain_one,D]=normalize(std::move(domain));
    auto [cover_one,C]=normalize(std::move(cover));
    if((!domain_one&&D.empty())||cover_one)return -1;
    if(domain_one&&C.empty())return -2;
    State state{{},std::move(C)};if(domain_one)state.first.push_back(1);
    else state.first=std::move(D);
    if(auto old=index_.find(state);old!=index_.end())return (int32_t)old->second;
    if(index_.size()>=state_limit_)throw std::runtime_error("[containment-mass] 状态上限");
    size_t at=equation_.size();index_.emplace(state,at);equation_.push_back({});
    std::string axis;i8 arity=0;
    auto choose=[&](const std::vector<Id>&side){for(Id id:side){const Node&u=manager_[id];
      if(u.kind!=Kind::Tree)continue;
      if(axis.empty()||std::tie(u.arity,u.axis)<std::tie(arity,axis))
        axis=u.axis,arity=u.arity;}};
    choose(state.first);choose(state.second);
    if(axis.empty())throw std::runtime_error("[containment-mass] 非终端状态没有树根");
    equation_[at].arity=arity;equation_[at].child.reserve(arity);
    for(i8 branch=0;branch<arity;++branch){std::vector<Id>nextD,nextC;
      nextD.reserve(state.first.size());nextC.reserve(state.second.size());
      for(Id id:state.first)nextD.push_back(cofactor(id,axis,arity,branch));
      for(Id id:state.second)nextC.push_back(cofactor(id,axis,arity,branch));
      int32_t child=build(std::move(nextD),std::move(nextC));
      equation_[at].child.push_back(child);}
    return (int32_t)at;
  }
public:
  explicit ContainmentMassSolver(Manager&manager,size_t state_limit=2000000):
    manager_(manager),state_limit_(state_limit){}
  ContainmentMassAudit audit(std::vector<Id>domain,std::vector<Id>cover,
    size_t iteration_limit=2048,long double tolerance=1e-18L){
    ContainmentMassAudit answer;int32_t root=build(std::move(domain),std::move(cover));
    answer.states=equation_.size();answer.cofactors=cofactor_.size();
    if(root==-1)return answer;
    if(root==-2){answer.mass=1;return answer;}
    std::vector<long double>value(equation_.size()),next(value.size());
    for(size_t iteration=0;iteration<iteration_limit;++iteration){long double delta=0;
      for(size_t i=0;i<equation_.size();++i){long double sum=0;
        for(int32_t child:equation_[i].child)
          sum+=child==-2?1.L:child==-1?0.L:value[(size_t)child];
        next[i]=sum/equation_[i].arity;delta=std::max(delta,std::abs(next[i]-value[i]));}
      value.swap(next);answer.iterations=iteration+1;if(delta<tolerance)break;
    }
    answer.mass=value[(size_t)root];return answer;
  }
};

/*
建议器只需反复询问“一个确定的 p 进点是否落在这个正则格里”。直接为每个
候选建立完整置换 DAG 会留下大量只用一次的节点；这里等价地把点的数码作
逆置换，再沿原 DAG 行走。样本由编号确定，因而搜索可复现；最后的结论仍由
Manager::subtract 精确重放，不依赖采样。
*/
class SampleEvaluator{
  const Manager&manager_;
  std::vector<size_t>node_axis_;
  std::vector<std::string>axis_;
  std::vector<i8>arity_;
  std::unordered_map<std::string,size_t>axis_index_;

  static uint64_t mix(uint64_t x){
    x+=0x9e3779b97f4a7c15ULL;
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x=(x^(x>>27))*0x94d049bb133111ebULL;
    return x^(x>>31);
  }
  i8 digit(uint64_t sample,size_t axis,size_t depth,
    const std::vector<std::vector<i8>>&shift)const{
    uint64_t x=mix(sample+0x632be59bd9b4e019ULL*(axis+1));
    x=mix(x+0x8cb92baa3f3d8dd7ULL*(depth+1));
    i8 value=(i8)(x%arity_[axis]);
    i8 moved=depth<shift[axis].size()?shift[axis][depth]:0;
    return (value+arity_[axis]-moved%arity_[axis])%arity_[axis];
  }
  bool visit(Id id,uint64_t sample,const std::vector<std::vector<i8>>&shift,
    std::vector<size_t>&depth)const{
    if(id<=1)return id==1;
    const Node&u=manager_[id];
    if(u.kind==Kind::Union){
      for(Id child:u.child)if(visit(child,sample,shift,depth))return true;
      return false;
    }
    size_t axis=node_axis_[id],old_depth=depth[axis];
    i8 branch=digit(sample,axis,depth[axis],shift);
    while(u.recursive&&branch==u.pos){
      if(++depth[axis]>=512){depth[axis]=old_depth;return false;}
      branch=digit(sample,axis,depth[axis],shift);
    }
    ++depth[axis];bool answer=visit(u.child[branch],sample,shift,depth);
    depth[axis]=old_depth;return answer;
  }
public:
  explicit SampleEvaluator(const Manager&manager):manager_(manager),
      node_axis_(manager.nodes(),std::numeric_limits<size_t>::max()){
    for(Id id=2;id<manager.nodes();++id){const Node&u=manager[id];
      if(u.kind!=Kind::Tree)continue;
      auto [at,inserted]=axis_index_.emplace(u.axis,axis_.size());
      if(inserted)axis_.push_back(u.axis),arity_.push_back(u.arity);
      else if(arity_[at->second]!=u.arity)
        throw std::runtime_error("[regular_lattice] 同一坐标出现不同叉数");
      node_axis_[id]=at->second;
    }
  }
  std::vector<std::vector<i8>> shifts(const std::map<std::pair<i8,size_t>,i8>&value)const{
    std::vector<std::vector<i8>>answer(axis_.size());
    for(size_t i=0;i<axis_.size();++i)try{
      i8 q=std::stoull(axis_[i]);for(const auto&[key,shift]:value)if(key.first==q){
        if(answer[i].size()<=key.second)answer[i].resize(key.second+1);
        answer[i][key.second]=shift;}
    }catch(...){}
    return answer;
  }
  bool contains(Id root,uint64_t sample,const std::vector<std::vector<i8>>&shift)const{
    if(shift.size()!=axis_.size())throw std::runtime_error("[regular_lattice] 样本置换维数错误");
    std::vector<size_t>depth(axis_.size());return visit(root,sample,shift,depth);
  }
};

}
