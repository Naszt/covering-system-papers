#pragma once
/*
大型递归构造的通用证书连接层。

.nrec 负责精确保存每个集合的箭头 AST 和模深度资源；.cproof 负责
论文从上一节带入的相对洞与 x 上下文。本文件不再引入数学表达式，
检查两份证书的模块接口，并在具名洞的有限分配格上重放 plus=1 / sub=0。
这里的 `prior-context` 仍只是宏观接口；每个 x 的绝对分支位置必须另由
`auditExactCover` 或代表元指派证书解除，不能仅凭本层输出完整覆盖结论。

箭头的有限化直接实例化 `covering.md` 的统一收尾引理：只选一个
未出现的新素数 r，检查各种叉数的一层终止恒等式，再对箭头嵌套层数
归纳。因此不需要给每个 DAG 箭头人工分配一个新素数。
*/
#include<bits/stdc++.h>
#include"macro_proof.hpp"
#include"construction_frontend.hpp"

namespace construction_certificate{

using construction_frontend::Kind;
using construction_frontend::Ptr;

struct Principal{
  Ptr term;
  size_t depth=std::numeric_limits<size_t>::max();
  size_t explicit_holes=0;
};

inline size_t slots(const Ptr&u){return (size_t)u->prime-1;}

inline void findPrincipal(const Ptr&u,unsigned long long prime,size_t depth,
  Principal&answer,std::unordered_set<const construction_frontend::Term*>&seen){
  if(!u||!seen.insert(u.get()).second)return;
  if((u->kind==Kind::Arrow||u->kind==Kind::Split)&&u->prime==prime&&
     depth<answer.depth){
    answer.term=u;answer.depth=depth;
    size_t total=u->kind==Kind::Arrow?slots(u):(size_t)u->prime;
    answer.explicit_holes=total>u->child.size()?total-u->child.size():0;
    for(const auto&v:u->child)if(v->kind==Kind::Empty)++answer.explicit_holes;
  }
  for(const auto&v:u->child)findPrincipal(v,prime,depth+1,answer,seen);
}

inline Principal principal(const Ptr&root,unsigned long long prime){
  Principal answer;std::unordered_set<const construction_frontend::Term*>seen;
  findPrincipal(root,prime,0,answer,seen);return answer;
}

inline bool containsAtom(const Ptr&u,unsigned long long value,
  std::unordered_set<const construction_frontend::Term*>&seen){
  if(!u||!seen.insert(u.get()).second)return false;
  if(u->kind==Kind::Atom&&u->value==value)return true;
  for(const auto&v:u->child)if(containsAtom(v,value,seen))return true;
  return false;
}

inline size_t topPartsWithAtom(const Ptr&root,unsigned long long value){
  std::vector<Ptr>part=root->kind==Kind::Sum?root->child:std::vector<Ptr>{root};
  size_t answer=0;for(const auto&u:part){
    std::unordered_set<const construction_frontend::Term*>seen;
    answer+=containsAtom(u,value,seen);
  }
  return answer;
}

inline bool hasDescendantEmpty(const Ptr&root){
  std::unordered_set<const construction_frontend::Term*>seen;
  std::function<bool(const Ptr&)>visit=[&](const Ptr&u){
    if(!seen.insert(u.get()).second)return false;
    if(u->kind==Kind::Empty)return true;
    return std::any_of(u->child.begin(),u->child.end(),visit);
  };
  return visit(root);
}

struct AstCount{
  size_t unique_nodes=0,unique_arrows=0,arrow_occurrences=0;
  unsigned long long x_occurrences=0,empty_occurrences=0;
  unsigned long long largest_prime=0;
  bool well_formed=1;
};

inline AstCount countAst(const Ptr&root){
  AstCount answer;std::unordered_set<const construction_frontend::Term*>seen;
  std::function<void(const Ptr&)>unique=[&](const Ptr&u){
    if(!seen.insert(u.get()).second)return;
    ++answer.unique_nodes;
    if(u->kind==Kind::Arrow){++answer.unique_arrows;
      answer.well_formed&=u->child.size()<=slots(u);}
    if(u->kind==Kind::Arrow||u->kind==Kind::Split)
      answer.largest_prime=std::max<unsigned long long>(answer.largest_prime,u->prime);
    if(u->kind==Kind::Atom){unsigned long long n=u->value;
      for(unsigned long long p=2;p<=n/p;++p)if(n%p==0){
        answer.largest_prime=std::max(answer.largest_prime,p);while(n%p==0)n/=p;
      }
      if(n>1)answer.largest_prime=std::max(answer.largest_prime,n);
    }
    for(const auto&v:u->child)unique(v);
  };
  std::function<void(const Ptr&)>occurrence=[&](const Ptr&u){
    if(u->kind==Kind::Arrow)++answer.arrow_occurrences;
    if(u->kind==Kind::Covered)++answer.x_occurrences;
    if(u->kind==Kind::Empty)++answer.empty_occurrences;
    for(const auto&v:u->child)occurrence(v);
  };
  unique(root);occurrence(root);return answer;
}

struct TailCertificate{
  unsigned long long auxiliary=0;
  size_t max_nesting=0;
  std::set<unsigned long long>arity;
};

struct Audit{
  macro_proof::Audit macro;
  AstCount ast;
  bool ast_links=1,prior_policy=1,hole_plus=1,hole_sub=1,finite=1;
  size_t linked_modules=0,closed_hole_groups=0;
  unsigned long long closed_hole_inputs=0;
  TailCertificate tail;
  std::vector<std::string>error;
  inline bool ok()const{return macro.ok()&&ast_links&&prior_policy&&hole_plus&&hole_sub&&
    finite&&ast.well_formed;}
};

inline bool localFiniteIdentity(unsigned long long q,unsigned long long r){
  regular_lattice::Manager manager;
  std::vector<regular_lattice::Id>terminal(r,manager.one());
  auto terminator=manager.tree("aux:"+std::to_string(r),r,0,r-1,std::move(terminal));
  std::vector<regular_lattice::Id>exit(q,manager.one());exit[q-1]=manager.zero();
  auto finite_exit=manager.tree("q:"+std::to_string(q),q,0,q-1,std::move(exit));
  std::vector<regular_lattice::Id>tail(q,manager.zero());tail[q-1]=terminator;
  auto finite_tail=manager.tree("q:"+std::to_string(q),q,0,q-1,std::move(tail));
  auto covered=manager.plus(finite_exit,finite_tail);
  return covered==manager.one()&&manager.subtract(manager.one(),covered,1)==manager.zero();
}

inline Audit audit(construction_frontend::Document&document,const Ptr&root,
  const macro_proof::Construction&construction){
  Audit answer;answer.macro=macro_proof::audit(construction);answer.ast=countAst(root);
  auto fail=[&](bool&part,const std::string&why){part=0;answer.error.push_back(why);};

  //将每个宏观模块绑定到真实 AST，并检查它的主箭头接口。
  for(const auto&[p,module]:construction.module){
    std::vector<Ptr>witness;
    try{for(const auto&name:module.witness)witness.push_back(document.named(name));}
    catch(const std::exception&e){fail(answer.ast_links,"module "+std::to_string(p)+
      " 无法取得 witness: "+e.what());continue;}
    if(witness.empty()){fail(answer.ast_links,"module "+std::to_string(p)+" witness 为空");continue;}
    bool linked=0;
    for(const auto&u:witness){
      if(module.kind==macro_proof::Kind::Bridge){
        linked|=topPartsWithAtom(u,p)>=module.have;
        continue;
      }
      auto main=principal(u,p);if(!main.term)continue;linked=1;
      if(module.kind==macro_proof::Kind::Arrow){
        if(main.term->kind!=Kind::Arrow)
          fail(answer.ast_links,"module "+std::to_string(p)+" 的主节点不是箭头");
        if(module.interface=="full"&&main.explicit_holes)
          fail(answer.ast_links,"module "+std::to_string(p)+" 声明 full 却有显式洞");
        if(module.interface=="root-open"&&main.explicit_holes!=module.open)
          fail(answer.ast_links,"module "+std::to_string(p)+" 的根洞数与 open 不等");
        if(module.interface=="nested-open"&&
           (main.explicit_holes||!hasDescendantEmpty(u)))
          fail(answer.ast_links,"module "+std::to_string(p)+" 的 nested-open 形状不符");
      }
    }
    if(!linked)fail(answer.ast_links,"module "+std::to_string(p)+" 未与 AST 主坐标绑定");
    else ++answer.linked_modules;
  }

  //x 不是新洞，而是“前序已覆盖”的类型化引用。它只在宏证书的
  //prior-context 策略与 AST witness/具名洞图均通过时才能解除。
  answer.prior_policy=construction.x_policy=="prior-context"&&answer.ast_links&&answer.macro.graph;
  if(!answer.prior_policy)answer.error.push_back("x 的 prior-context 宏策略未建立");

  //在每个 module 的 need 个输入上构造有限布尔分配格。have 先填直接输入，
  //具名 hole 的 closer 证明递归填满剩余输入。
  regular_lattice::Manager manager;std::map<unsigned long long,regular_lattice::Id>proved;
  std::set<unsigned long long>active;
  std::function<regular_lattice::Id(unsigned long long)>solve=[&](unsigned long long p){
    if(auto i=proved.find(p);i!=proved.end())return i->second;
    if(!active.insert(p).second)return manager.zero();
    const auto&m=construction.module.at(p);regular_lattice::Id result=manager.one();
    if(m.kind==macro_proof::Kind::Arrow){
      std::vector<regular_lattice::Id>direct(m.need,manager.zero());
      size_t filled=(size_t)(m.need-m.open);
      for(size_t i=0;i<filled;++i)direct[i]=manager.one();
      auto direct_id=manager.tree("module:"+std::to_string(p),m.need,0,m.need-1,
        std::move(direct));
      bool children=std::all_of(m.child.begin(),m.child.end(),[&](auto q){
        return solve(q)==manager.one();});
      std::vector<regular_lattice::Id>late(m.need,manager.zero());
      if(children)for(size_t i=filled;i<m.need;++i)late[i]=manager.one();
      auto late_id=manager.tree("module:"+std::to_string(p),m.need,0,m.need-1,
        std::move(late));
      result=manager.plus(direct_id,late_id);
    }else if(m.kind==macro_proof::Kind::Bridge){
      result=m.have>=m.need?manager.one():manager.zero();
    }else{
      result=(p==2||std::all_of(m.child.begin(),m.child.end(),[&](auto q){
        return solve(q)==manager.one();}))?manager.one():manager.zero();
    }
    active.erase(p);return proved[p]=result;
  };
  regular_lattice::Id global=manager.one();
  for(auto p:construction.root)if(solve(p)!=manager.one())global=manager.zero();
  answer.hole_plus=global==manager.one();
  answer.hole_sub=manager.subtract(manager.one(),global,1)==manager.zero();
  if(!answer.hole_plus)answer.error.push_back("具名洞分配格 plus != 1");
  if(!answer.hole_sub)answer.error.push_back("具名洞分配格 sub != 0");
  answer.closed_hole_groups=construction.hole.size();
  for(const auto&[name,h]:construction.hole)(void)name,answer.closed_hole_inputs+=h.count;

  //统一收尾引理只需一个未出现的新素数。对 Product 箭头层数相加，
  //对 Sum/Split 取最大值，得到文章归纳中真正需要的最大嵌套层数。
  answer.tail.auxiliary=construction.compact_terminator;
  if(!isPrime(answer.tail.auxiliary)||answer.tail.auxiliary<=answer.ast.largest_prime)
    fail(answer.finite,"compact_terminator 没有越过 AST 的真实最大素因子");
  std::unordered_map<const construction_frontend::Term*,size_t>nesting;
  std::unordered_set<const construction_frontend::Term*>seen;
  std::function<size_t(const Ptr&)>finite=[&](const Ptr&u)->size_t{
    if(auto old=nesting.find(u.get());old!=nesting.end())return old->second;
    size_t depth=0;
    if(u->kind==Kind::Product){
      for(const auto&v:u->child)depth+=finite(v);
    }else{
      for(const auto&v:u->child)depth=std::max(depth,finite(v));
      if(u->kind==Kind::Arrow)++depth;
    }
    if(seen.insert(u.get()).second&&u->kind==Kind::Arrow)
      answer.tail.arity.insert(u->prime);
    return nesting[u.get()]=depth;
  };
  answer.tail.max_nesting=finite(root);
  for(auto q:answer.tail.arity)
    if(!localFiniteIdentity(q,answer.tail.auxiliary))
      fail(answer.finite,"统一收尾的一层恒等式失败: q="+std::to_string(q));
  return answer;
}

inline void report(const Audit&a){
  std::cout<<"宏证书与 AST 接口: "<<(a.ast_links?"通过":"失败")
    <<"（"<<a.linked_modules<<" 个模块）\n"
    <<"相对旧洞: "<<a.closed_hole_groups<<" 组 / "<<a.closed_hole_inputs
    <<" 个输入全部闭合\n"
    <<"x 宏策略: "<<(a.prior_policy?"prior-context 接口通过":"未建立")
    <<"（不等于逐位置代表元证书）\n"
    <<"洞格恒等式: plus="<<(a.hole_plus?"1":"未满")
    <<"，sub="<<(a.hole_sub?"0":"非零")<<"\n"
    <<"统一收尾: 新素数 "<<a.tail.auxiliary<<"，"
    <<a.tail.arity.size()<<" 种叉数，最大箭头嵌套 "<<a.tail.max_nesting<<" 层，"
    <<(a.finite?"收尾引理前提通过":"失败")<<"\n"
    <<"AST: unique-nodes="<<a.ast.unique_nodes<<", arrow-occurrences="
    <<a.ast.arrow_occurrences<<", x-occurrences="<<a.ast.x_occurrences
    <<", largest-prime="<<a.ast.largest_prime<<"\n";
  for(const auto&e:a.macro.error)std::cout<<"  - "<<e<<'\n';
  for(const auto&e:a.error)std::cout<<"  - "<<e<<'\n';
}

}//namespace construction_certificate
