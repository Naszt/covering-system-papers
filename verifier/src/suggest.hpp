#pragma once
/*
有限构造的第一版建议器与轻量性能剖析。

建议器只提出内核已经证明“完全位于当前空缺中”的 Box。它不会把启发式候选
混成合法构造：若候选深度向量已经使用，明确标记 DEPTH_CONFLICT；只有
PROVED_CANDIDATE 才能在不破坏覆盖与模互异条件的前提下直接加入。
*/
#include"prefix_mdd.hpp"

namespace suggestions{

struct Profile{
  prefix_mdd::Order order=prefix_mdd::Order::AxisMajor;
  size_t arena_nodes=0,reachable_nodes=0,cache=0;
  double milliseconds=0;
};

inline Profile profile(const finite_box::Cover&cover,prefix_mdd::Order order){
  auto begin=std::chrono::steady_clock::now();
  prefix_mdd::Manager manager(prefix_mdd::schema(cover,order));auto proof=prefix_mdd::prove(manager,cover);
  auto end=std::chrono::steady_clock::now();
  return {order,manager.nodes(),manager.reachable(proof.root),manager.cachedOperations(),
    std::chrono::duration<double,std::milli>(end-begin).count()};
}

inline std::string show(prefix_mdd::Order order){return order==prefix_mdd::Order::AxisMajor?"axis-major":"depth-major";}

struct Candidate{
  finite_box::Box box;
  std::vector<size_t>depth;
  bool depth_available=0;
  size_t collision=0,total_depth=0,new_nodes=0,reachable_before=0,reachable_after=0;
  std::string gain;
};

struct Result{
  bool initially_full=0,completed_by_candidates=0;
  std::vector<Candidate>candidate;
};

inline Result suggest(const finite_box::Cover&cover,size_t limit=8){
  Result ans;prefix_mdd::Manager manager(prefix_mdd::schema(cover));
  prefix_mdd::NodeId root=manager.compile(cover);ans.initially_full=root==1;
  finite_box::Cover occupied=cover;
  std::map<std::vector<size_t>,size_t>used;
  for(size_t i=0;i<cover.box.size();++i)used.emplace(finite_box::depthVector(cover.box[i],cover.space.axis.size()),i);

  while(root!=1&&ans.candidate.size()<limit){
    auto point=manager.counterexample(root);if(!point)break;
    finite_box::Box hole=finite_box::maximalHole(occupied,*point);
    auto depth=finite_box::depthVector(hole,cover.space.axis.size());auto old=used.find(depth);
    size_t before=manager.nodes(),reachable_before=manager.reachable(root);
    prefix_mdd::NodeId term=manager.compile(hole);
    prefix_mdd::NodeId next=manager.unite(root,term);size_t after=manager.nodes();
    Candidate c;c.box=hole;c.depth=depth;c.depth_available=old==used.end();
    c.collision=c.depth_available?0:old->second+1;
    c.total_depth=std::accumulate(depth.begin(),depth.end(),(size_t)0);
    c.new_nodes=after-before;c.reachable_before=reachable_before;c.reachable_after=manager.reachable(next);
    c.gain=manager.measure(term);ans.candidate.push_back(std::move(c));
    used.emplace(depth,cover.box.size()+ans.candidate.size()-1);
    occupied.box.push_back(std::move(hole));root=next;
  }
  ans.completed_by_candidates=root==1;return ans;
}

inline void report(const finite_box::Cover&cover,const Result&ans){
  if(ans.initially_full){std::cout<<"当前构造已经覆盖全集，不需要补洞。\n";return;}
  std::cout<<"=== 下一步候选（每项均已证明位于当前空缺）===\n";
  for(size_t i=0;i<ans.candidate.size();++i){const Candidate&c=ans.candidate[i];
    std::cout<<'['<<i+1<<"] "<<finite_box::show(cover.space,c.box)<<"\n"
      <<"    depth="<<finite_box::showDepth(cover.space,c.depth)
      <<"，总深度="<<c.total_depth<<"，精确增益="<<c.gain<<"\n"
      <<"    DAG: reachable "<<c.reachable_before<<" -> "<<c.reachable_after
      <<"，新建节点="<<c.new_nodes<<"\n";
    if(c.depth_available)std::cout<<"    状态: PROVED_CANDIDATE（深度向量尚未使用）\n";
    else std::cout<<"    状态: DEPTH_CONFLICT（与原/前序 Box "<<c.collision
      <<" 同模；需继续细分或引入新坐标）\n";
  }
  std::cout<<"候选并是否填满当前空缺: "<<(ans.completed_by_candidates?"是":"否（达到输出上限）")<<"\n";
}

inline void reportProfile(const finite_box::Cover&cover){
  Profile a=profile(cover,prefix_mdd::Order::AxisMajor),b=profile(cover,prefix_mdd::Order::DepthMajor);
  std::cout<<"=== 变量顺序剖析 ===\n";
  for(const Profile&p:{a,b})std::cout<<show(p.order)<<": arena="<<p.arena_nodes
    <<"，reachable="<<p.reachable_nodes<<"，cache="<<p.cache<<"，time="
    <<std::fixed<<std::setprecision(3)<<p.milliseconds<<" ms\n";
  const Profile&best=std::tie(a.reachable_nodes,a.arena_nodes)<std::tie(b.reachable_nodes,b.arena_nodes)?a:b;
  std::cout<<"本输入建议顺序: "<<show(best.order)<<"\n";
}

}//namespace suggestions
