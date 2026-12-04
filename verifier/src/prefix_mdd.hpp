#pragma once
/*
规范化前缀 MDD。

有限 Box 先被编译成多值判定图。每个变量是“某坐标第 d 层走哪条分支”，
变量的取值数就是该坐标的分叉数。节点只允许三种语义：

  0                       空集
  1                       当前子空间的全集
  Split(slot, child[0..p-1])

make() 同时执行两条规范化规则：
1. 完全相同的节点只保存一份（hash-consing）；
2. 若所有孩子相同，直接返回该孩子。

因此同一 Schema、同一变量顺序下，集合有唯一 NodeId。union/intersection/
difference 都是对 DAG 的带缓存 apply，不展开公共细分中的每一个点。
*/
#include"finite_box.hpp"

namespace prefix_mdd{

using NodeId=uint32_t;
using Big=finite_box::Big;

struct Slot{
  size_t axis=0,depth=0;
  unsigned long long arity=0;
};

enum class Order{AxisMajor,DepthMajor,Frequency};

struct Schema{
  finite_box::Space space;
  std::vector<size_t>max_depth;
  std::vector<Slot>slot;
  std::vector<std::vector<size_t>>at;//at[axis][depth] -> slot
  Order order=Order::AxisMajor;
};

inline Schema schema(const finite_box::Cover&cover,Order order=Order::AxisMajor){
  Schema ans;ans.space=cover.space;ans.order=order;
  ans.max_depth.assign(ans.space.axis.size(),0);
  for(const auto&box:cover.box)for(const auto&prefix:box.prefix)
    ans.max_depth[prefix.axis]=std::max(ans.max_depth[prefix.axis],prefix.digit.size());
  ans.at.resize(ans.space.axis.size());
  for(size_t i=0;i<ans.at.size();++i)ans.at[i].resize(ans.max_depth[i]);
  auto add=[&](size_t axis,size_t depth){
    ans.at[axis][depth]=ans.slot.size();
    ans.slot.push_back({axis,depth,ans.space.axis[axis].arity});
  };
  if(order==Order::AxisMajor){
    for(size_t axis=0;axis<ans.space.axis.size();++axis)
      for(size_t depth=0;depth<ans.max_depth[axis];++depth)add(axis,depth);
  }else if(order==Order::DepthMajor){
    size_t high=ans.max_depth.empty()?0:*std::max_element(ans.max_depth.begin(),ans.max_depth.end());
    for(size_t depth=0;depth<high;++depth)
      for(size_t axis=0;axis<ans.space.axis.size();++axis)
        if(depth<ans.max_depth[axis])add(axis,depth);
  }else{
    struct Candidate{size_t axis=0,depth=0,frequency=0;};
    std::vector<Candidate>candidate;
    for(size_t axis=0;axis<ans.space.axis.size();++axis)
      for(size_t depth=0;depth<ans.max_depth[axis];++depth)
        candidate.push_back({axis,depth,0});
    for(const auto&box:cover.box)for(const auto&prefix:box.prefix)
      for(size_t depth=0;depth<prefix.digit.size();++depth)
        for(auto&slot:candidate)if(slot.axis==prefix.axis&&slot.depth==depth){
          ++slot.frequency;break;
        }
    /* DNF 的高频、低分叉槽先判定，通常最早把大量 Box 合成 1；用交叉
       乘法比较 frequency/(arity-1)，避免浮点分数改变确定性。 */
    std::stable_sort(candidate.begin(),candidate.end(),[&](const Candidate&a,const Candidate&b){
      auto pa=ans.space.axis[a.axis].arity-1,pb=ans.space.axis[b.axis].arity-1;
      auto left=(long double)a.frequency*pb,right=(long double)b.frequency*pa;
      if(left!=right)return left>right;
      if(a.depth!=b.depth)return a.depth<b.depth;
      return a.axis<b.axis;
    });
    for(const auto&slot:candidate)add(slot.axis,slot.depth);
  }
  return ans;
}

struct Edge{
  size_t digit=0;NodeId child=0;
  bool operator==(const Edge&b)const{return digit==b.digit&&child==b.child;}
};

struct Node{
  size_t slot=std::numeric_limits<size_t>::max();
  //满 p 叉节点通常只有一两个分支不同。用“默认子树 + 例外”保存，
  //而不是为 199 叉节点无条件复制 199 个 NodeId。
  NodeId fallback=0;
  std::vector<Edge>edge;
};

struct NodeKey{
  size_t slot=0;std::vector<NodeId>child;
  bool operator==(const NodeKey&b)const{return slot==b.slot&&child==b.child;}
};

struct NodeKeyHash{
  size_t operator()(const NodeKey&x)const{
    size_t h=x.slot+0x9e3779b97f4a7c15ull;
    for(NodeId y:x.child)h^=(size_t)y+0x9e3779b97f4a7c15ull+(h<<6)+(h>>2);
    return h;
  }
};

enum class Op:uint8_t{Union,Intersection,Difference};

struct ApplyKey{
  Op op;NodeId a,b;
  bool operator==(const ApplyKey&x)const{return op==x.op&&a==x.a&&b==x.b;}
};

struct ApplyKeyHash{
  size_t operator()(const ApplyKey&x)const{
    return ((size_t)x.a*1000003ull)^((size_t)x.b*9176ull)^((size_t)x.op*37ull);
  }
};

class Manager{
private:
  static constexpr NodeId collision_=std::numeric_limits<NodeId>::max();
  Schema schema_;
  std::vector<Node>node_{{},{} };//0=false, 1=true
  //unique_ 只保存结构哈希 -> NodeId。真正的子表只在 node_ 中
  //保存一份；冲突桶内再与 node_ 逐项比较。旧实现把每个
  //子表在 NodeKey 和 Node 各复制一份，百万节点时内存与分配
  //开销都很大。
  std::unordered_multimap<size_t,NodeId>unique_;
  std::unordered_map<ApplyKey,NodeId,ApplyKeyHash>apply_cache_;
  //distinctMdd 只会把互不相交的项插入并集。这里把
  //intersection(root,term)==0 与 union(root,term) 合成一次遍历。
  //collision_ 是“发现交集”的缓存值，不是真实 NodeId。
  std::unordered_map<ApplyKey,NodeId,ApplyKeyHash>disjoint_cache_;

  inline size_t variable(NodeId u)const{
    return u<=1?std::numeric_limits<size_t>::max():node_.at(u).slot;
  }

  inline NodeId childAt(NodeId u,size_t digit)const{
    const Node&node=node_.at(u);
    auto it=std::lower_bound(node.edge.begin(),node.edge.end(),digit,
      [](const Edge&edge,size_t value){return edge.digit<value;});
    return it!=node.edge.end()&&it->digit==digit?it->child:node.fallback;
  }

  NodeId terminal(Op op,NodeId a,NodeId b)const{
    bool x=a==1,y=b==1;
    if(op==Op::Union)return x||y;
    if(op==Op::Intersection)return x&&y;
    return x&&!y;
  }

  static uint64_t mix(uint64_t h,uint64_t x){
    h^=x+0x9e3779b97f4a7c15ull+(h<<6)+(h>>2);return h;
  }

public:
  explicit Manager(Schema schema):schema_(std::move(schema)){}

  inline const Schema&getSchema()const{return schema_;}
  inline const Node&get(NodeId u)const{return node_.at(u);}
  inline NodeId child(NodeId u,size_t digit)const{return childAt(u,digit);}
  std::vector<NodeId>denseChildren(NodeId u)const{
    if(u<=1)return {};
    std::vector<NodeId>answer(schema_.slot[node_[u].slot].arity,node_[u].fallback);
    for(const Edge&edge:node_[u].edge)answer[edge.digit]=edge.child;
    return answer;
  }
  inline size_t nodes()const{return node_.size();}
  inline size_t cachedOperations()const{return apply_cache_.size();}
  inline size_t cachedDisjointOperations()const{return disjoint_cache_.size();}

  //大型构造对 hash 表扩容很敏感。只预留一个保守下界，
  //不按最终节点数一次占满内存。
  void reserve(size_t nodes,size_t operations){
    node_.reserve(std::max(node_.size(),nodes));
    unique_.max_load_factor(.80f);apply_cache_.max_load_factor(.80f);
    disjoint_cache_.max_load_factor(.80f);
    unique_.reserve(nodes);apply_cache_.reserve(operations);
    disjoint_cache_.reserve(operations/4);
  }

  /*
  NodeId 的规范性由 node_ 与 unique_ 保证；apply 缓存只是加速表。
  大型搜索完成一个逻辑阶段后可以清掉它，保留所有已经构造出的 MDD，
  避免旧查询长期占用内存。这个操作不改变任何集合的语义。
  */
  void clearOperationCache(){apply_cache_.clear();disjoint_cache_.clear();}

  size_t reachable(NodeId root)const{
    std::set<NodeId>seen;std::function<void(NodeId)>go=[&](NodeId u){
      if(!seen.insert(u).second||u<=1)return;
      go(node_[u].fallback);for(const Edge&edge:node_[u].edge)go(edge.child);
    };
    go(root);return seen.size();
  }

  NodeId make(size_t slot,std::vector<NodeId>child){
    if(slot>=schema_.slot.size())throw std::runtime_error("[MDD] slot 越界");
    if(child.size()!=schema_.slot[slot].arity)throw std::runtime_error("[MDD] 子节点数与分叉数不符");
    if(std::all_of(child.begin()+1,child.end(),[&](NodeId x){return x==child[0];}))return child[0];
    std::unordered_map<NodeId,size_t>frequency;
    for(NodeId value:child)++frequency[value];
    NodeId fallback=child[0];size_t best=0;
    for(const auto&[value,count]:frequency)
      if(count>best||(count==best&&value<fallback))fallback=value,best=count;
    std::vector<Edge>edge;edge.reserve(child.size()-best);
    for(size_t digit=0;digit<child.size();++digit)
      if(child[digit]!=fallback)edge.push_back({digit,child[digit]});
    size_t hash=mix(slot+0x9e3779b97f4a7c15ull,fallback);
    for(const Edge&item:edge)hash=mix(mix(hash,item.digit),item.child);
    auto [begin,end]=unique_.equal_range(hash);
    for(auto it=begin;it!=end;++it){const Node&old=node_[it->second];
      if(old.slot==slot&&old.fallback==fallback&&old.edge==edge)return it->second;
    }
    if(node_.size()>=std::numeric_limits<NodeId>::max())throw std::runtime_error("[MDD] NodeId 耗尽");
    NodeId id=(NodeId)node_.size();node_.push_back({slot,fallback,std::move(edge)});
    unique_.emplace(hash,id);return id;
  }

  NodeId apply(Op op,NodeId a,NodeId b){
    if(op!=Op::Difference&&a>b)std::swap(a,b);//交换律减少缓存
    if(a<=1&&b<=1)return terminal(op,a,b);
    if(op==Op::Union){if(a==1||b==1)return 1;if(a==0)return b;if(b==0)return a;if(a==b)return a;}
    if(op==Op::Intersection){if(a==0||b==0)return 0;if(a==1)return b;if(b==1)return a;if(a==b)return a;}
    if(op==Op::Difference){if(a==0||b==1||a==b)return 0;if(b==0)return a;}
    ApplyKey key{op,a,b};auto old=apply_cache_.find(key);if(old!=apply_cache_.end())return old->second;
    size_t va=variable(a),vb=variable(b),v=std::min(va,vb);
    if(v==std::numeric_limits<size_t>::max())return terminal(op,a,b);
    std::vector<NodeId>child(schema_.slot[v].arity);
    for(size_t i=0;i<child.size();++i){
      NodeId x=va==v?childAt(a,i):a,y=vb==v?childAt(b,i):b;
      child[i]=apply(op,x,y);
    }
    NodeId ans=make(v,std::move(child));apply_cache_.emplace(key,ans);return ans;
  }

  inline NodeId unite(NodeId a,NodeId b){return apply(Op::Union,a,b);}
  inline NodeId intersect(NodeId a,NodeId b){return apply(Op::Intersection,a,b);}
  inline NodeId subtract(NodeId a,NodeId b){return apply(Op::Difference,a,b);}

  struct InsertResult{bool disjoint=1;NodeId root=0;};

  /*
  在已知每个新 term 应与 root 不交的构造里，同时完成两件事：
    1. 如果某条分支同时非空，立即返回冲突；
    2. 否则在回溯时直接建出 root + term。
  原先的写法要先 apply(Intersection)，再 apply(Union)，还各自保存
  一份 apply 缓存；这是 Nielsen 百万深度族重放的主要常数开销。
  */
  InsertResult insertDisjoint(NodeId a,NodeId b){
    if(a>b)std::swap(a,b);//交换律减少缓存
    if(a==0)return {1,b};
    if(a==b||a==1||b==1)return {0,0};
    ApplyKey key{Op::Union,a,b};
    if(auto old=disjoint_cache_.find(key);old!=disjoint_cache_.end())
      return {old->second!=collision_,old->second==collision_?0:old->second};
    size_t va=variable(a),vb=variable(b),v=std::min(va,vb);
    std::vector<NodeId>child(schema_.slot[v].arity);
    for(size_t i=0;i<child.size();++i){
      NodeId x=va==v?childAt(a,i):a,y=vb==v?childAt(b,i):b;
      auto part=insertDisjoint(x,y);
      if(!part.disjoint){disjoint_cache_.emplace(key,collision_);return {0,0};}
      child[i]=part.root;
    }
    NodeId answer=make(v,std::move(child));disjoint_cache_.emplace(key,answer);
    return {1,answer};
  }

  NodeId compile(const finite_box::Box&box){
    std::vector<std::optional<unsigned long long>>fixed(schema_.slot.size());
    for(const auto&prefix:box.prefix)for(size_t d=0;d<prefix.digit.size();++d)
      fixed[schema_.at[prefix.axis][d]]=prefix.digit[d];
    NodeId ans=1;
    for(size_t s=schema_.slot.size();s-->0;)if(fixed[s]){
      std::vector<NodeId>child(schema_.slot[s].arity,0);child[*fixed[s]]=ans;
      ans=make(s,std::move(child));
    }
    return ans;
  }

  NodeId compile(const finite_box::Cover&cover){
    NodeId ans=0;for(const auto&box:cover.box)ans=unite(ans,compile(box));return ans;
  }

  Big product(size_t begin,size_t end)const{
    Big ans=1;for(size_t i=begin;i<end;++i)ans*=schema_.slot[i].arity;return ans;
  }

  Big count(NodeId root)const{
    std::map<std::pair<NodeId,size_t>,Big>memo;
    std::function<Big(NodeId,size_t)>go=[&](NodeId u,size_t begin)->Big{
      if(u==0)return 0;
      if(u==1)return product(begin,schema_.slot.size());
      auto key=std::make_pair(u,begin);auto old=memo.find(key);if(old!=memo.end())return old->second;
      const Node&x=node_[u];Big ans=0;
      for(size_t digit=0;digit<schema_.slot[x.slot].arity;++digit)
        ans+=go(childAt(u,digit),x.slot+1);
      for(size_t i=begin;i<x.slot;++i)ans*=schema_.slot[i].arity;
      memo.emplace(key,ans);return ans;
    };
    return go(root,0);
  }

  std::string measure(NodeId root)const{
    Big a=count(root),b=product(0,schema_.slot.size());
    if(a.isZero())return "0/1";
    if(a==b)return "1/1";
    auto x=a.toU64(),y=b.toU64();std::ostringstream os;
    if(x&&y){auto g=std::gcd(*x,*y);os<<*x/g<<'/'<<*y/g;}
    else os<<a<<'/'<<b;//大数仍是精确分数，只是不做非必要的任意精度 gcd
    return os.str();
  }

  std::optional<std::vector<std::vector<unsigned long long>>>point(NodeId root)const{
    std::vector<std::vector<unsigned long long>>ans(schema_.space.axis.size());
    for(size_t i=0;i<ans.size();++i)ans[i].assign(schema_.max_depth[i],0);
    std::function<bool(NodeId)>go=[&](NodeId u){
      if(u==0)return false;
      if(u==1)return true;
      const Node&x=node_[u];
      for(size_t digit=0;digit<schema_.slot[x.slot].arity;++digit)if(childAt(u,digit)!=0){
        const Slot&s=schema_.slot[x.slot];ans[s.axis][s.depth]=digit;
        if(go(childAt(u,digit)))return true;
      }
      return false;
    };
    return go(root)?std::optional(ans):std::nullopt;
  }

  std::optional<std::vector<std::vector<unsigned long long>>>counterexample(NodeId root){
    return point(subtract(1,root));
  }

  //启发式搜索需要看到不同的洞，而不总是字典序第一个。
  //这里从每个非空子结点中随机选择；它不声称均匀采样，
  //但返回的点一定属于 root。
  template<class Rng>
  std::optional<std::vector<std::vector<unsigned long long>>>randomPoint(NodeId root,Rng&rng)const{
    if(root==0)return std::nullopt;
    std::vector<std::vector<unsigned long long>>answer(schema_.space.axis.size());
    for(size_t axis=0;axis<answer.size();++axis){
      answer[axis].resize(schema_.max_depth[axis]);
      for(auto&digit:answer[axis])digit=rng()%schema_.space.axis[axis].arity;
    }
    NodeId current=root;
    while(current>1){
      const Node&node=node_[current];std::vector<size_t>nonempty;
      for(size_t i=0;i<schema_.slot[node.slot].arity;++i)if(childAt(current,i))nonempty.push_back(i);
      size_t digit=nonempty[rng()%nonempty.size()];const Slot&slot=schema_.slot[node.slot];
      answer[slot.axis][slot.depth]=digit;current=childAt(current,digit);
    }
    return answer;
  }

  template<class Rng>
  std::optional<std::vector<std::vector<unsigned long long>>>randomCounterexample(NodeId root,Rng&rng){
    return randomPoint(subtract(1,root),rng);
  }

  bool contains(NodeId root,const std::vector<std::vector<unsigned long long>>&point)const{
    NodeId current=root;
    while(current>1){
      const Node&node=node_[current];const Slot&slot=schema_.slot[node.slot];
      current=childAt(current,point.at(slot.axis).at(slot.depth));
    }
    return current==1;
  }

  //先在整个有限周期中均匀取点，再拒绝已覆盖点。所以成功
  //样本在未覆盖集上严格均匀；与 randomPoint 的结构采样用途不同。
  template<class Rng>
  std::optional<std::vector<std::vector<unsigned long long>>>uniformCounterexample(
    NodeId root,Rng&rng,size_t attempts=100000)const{
    std::vector<std::vector<unsigned long long>>point(schema_.space.axis.size());
    for(size_t axis=0;axis<point.size();++axis)point[axis].resize(schema_.max_depth[axis]);
    for(size_t attempt=0;attempt<attempts;++attempt){
      for(size_t axis=0;axis<point.size();++axis)
        for(auto&digit:point[axis])digit=rng()%schema_.space.axis[axis].arity;
      if(!contains(root,point))return point;
    }
    return std::nullopt;
  }

  uint64_t digest(NodeId root)const{
    std::vector<std::optional<uint64_t>>memo(node_.size());
    std::function<uint64_t(NodeId)>go=[&](NodeId u){
      if(memo[u])return *memo[u];
      uint64_t h=u<=1?0xcbf29ce484222325ull+u:0x84222325cbf29ce4ull;
      if(u>1){h=mix(h,node_[u].slot);
        for(size_t digit=0;digit<schema_.slot[node_[u].slot].arity;++digit)
          h=mix(h,go(childAt(u,digit)));
      }
      return *(memo[u]=h);
    };
    return go(root);
  }

  std::string digestHex(NodeId root)const{
    std::ostringstream os;os<<std::hex<<std::setfill('0')<<std::setw(16)<<digest(root);return os.str();
  }
};

struct Step{
  size_t box=0;NodeId before=0,term=0,after=0;
  std::string before_hash,term_hash,after_hash;
};

struct Certificate{
  std::vector<Step>step;NodeId root=0;std::string root_hash;
  bool full=0;size_t nodes=0,cache=0;
};

inline Certificate prove(Manager&manager,const finite_box::Cover&cover){
  Certificate ans;NodeId root=0;
  for(size_t i=0;i<cover.box.size();++i){
    NodeId term=manager.compile(cover.box[i]),next=manager.unite(root,term);
    ans.step.push_back({i,root,term,next,manager.digestHex(root),manager.digestHex(term),manager.digestHex(next)});
    root=next;
  }
  ans.root=root;ans.root_hash=manager.digestHex(root);ans.full=root==1;
  ans.nodes=manager.nodes();ans.cache=manager.cachedOperations();return ans;
}

inline bool replay(const finite_box::Cover&cover,const Certificate&certificate,std::string&why){
  Manager manager(schema(cover));NodeId root=0;
  if(certificate.step.size()!=cover.box.size()){why="证书步骤数与 Box 数不符";return 0;}
  for(size_t i=0;i<cover.box.size();++i){
    NodeId term=manager.compile(cover.box[i]),next=manager.unite(root,term);const Step&s=certificate.step[i];
    if(s.box!=i||s.before!=root||s.term!=term||s.after!=next||s.before_hash!=manager.digestHex(root)
      ||s.term_hash!=manager.digestHex(term)||s.after_hash!=manager.digestHex(next)){
      why="第 "+std::to_string(i+1)+" 步与重放结果不符";return 0;
    }
    root=next;
  }
  if(root!=certificate.root||manager.digestHex(root)!=certificate.root_hash||certificate.full!=(root==1)){
    why="证书结论与重放根节点不符";return 0;
  }
  return 1;
}

inline void report(const finite_box::Cover&cover,Manager&manager,const Certificate&proof){
  std::cout<<"=== 前缀 MDD 证明 ===\nN_0 = 0\n";
  for(const Step&s:proof.step)std::cout<<"N_"<<s.box+1<<" = N_"<<s.box<<" + Box_"<<s.box+1
    <<" = #"<<s.after<<" ["<<s.after_hash<<"]\n";
  std::cout<<"MDD 节点: "<<proof.nodes<<"，apply 缓存: "<<proof.cache<<"\n"
    <<"精确测度: "<<manager.measure(proof.root)<<"\n";
  if(auto hole=manager.counterexample(proof.root))
    std::cout<<"未覆盖点: "<<finite_box::showPoint(cover.space,*hole)<<"\n"
      <<"极大空缺 Box: "<<finite_box::show(cover.space,finite_box::maximalHole(cover,*hole))<<"\n";
  std::string why;bool replayed=replay(cover,proof,why);
  std::cout<<"证书重放: "<<(replayed?"通过":"失败: "+why)<<"\n"
    <<"结论: "<<(proof.full?"FULL":"NOT_FULL")<<"\n";
}

}//namespace prefix_mdd
