#pragma once
/*
Lean 导出的第一个可信边界。

这个文件不把 C++ 打印的“通过”包装成 Lean 定理，而是把
.cproof 的 module / hole 数据直接导出，并在 Lean 中重新计算：
  - q 箭头的 q-1 容量账；
  - 具名洞的数量与 closer 接口；
  - 依赖边的存在性、可达性与严格降阶（无环）。

44 还会导出新增复制池和局部置换的数据，让 Lean 独立重算其容量。
百万锥 MDD、x 的继承和全局代表元还没有 Lean checker，所以导出
文件会明确标出这一点，不声称它已经是论文构造的 Lean 全证明。
*/
#include<bits/stdc++.h>
#include"macro_proof.hpp"

namespace lean_export{

//44 的新增部分只依赖 Owens 42 留出的局部接口。这里把新增配方本身
//交给 Lean 重算；旧 42 构造中的 x 继承与全局代表元仍不在此证明内。
inline std::string upgrade44RelativeBlock(){
  return R"LEAN(
/- The relative 44 patch.  C++ binds these rows to the parsed expression DAG;
   Lean independently checks that every copied source already exists, every
   complete q-arrow uses q-1 sources, and all local replacement counts close. -/
structure CopyGroup where
  copies : Nat
  value : Nat
  arity : Nat
  width : Nat
  source : Nat
  fixed : Bool
  fullArrow : Bool
deriving BEq, Repr

def sourceWidth (g : CopyGroup) : Nat := if g.fixed then 1 else g.width

def sourceEnd (g : CopyGroup) : Nat :=
  g.source + g.copies * sourceWidth g - 1

def poolCount (base : Nat) (recipe : List CopyGroup) : Nat :=
  recipe.foldl (fun made g => made + g.copies) base

def checkRecipeFrom : Nat -> List CopyGroup -> Bool
  | _, [] => true
  | made, g :: rest =>
      decide (0 < g.copies) && decide (0 < g.source) &&
      decide (sourceEnd g <= made) &&
      (!g.fullArrow || (!g.fixed && g.width == g.arity - 1)) &&
      checkRecipeFrom (made + g.copies) rest

def poolA : List CopyGroup := [
  { copies := 4,  value := 3,  arity := 3,  width := 1,  source := 1, fixed := true,  fullArrow := false },
  { copies := 2,  value := 9,  arity := 3,  width := 2,  source := 1, fixed := false, fullArrow := true  },
  { copies := 10, value := 7,  arity := 7,  width := 1,  source := 1, fixed := true,  fullArrow := false },
  { copies := 10, value := 49, arity := 7,  width := 1,  source := 1, fixed := false, fullArrow := false },
  { copies := 30, value := 5,  arity := 5,  width := 1,  source := 1, fixed := true,  fullArrow := false },
  { copies := 7,  value := 25, arity := 5,  width := 4,  source := 1, fixed := false, fullArrow := true  },
  { copies := 6,  value := 11, arity := 11, width := 10, source := 1, fixed := false, fullArrow := true  },
  { copies := 6,  value := 13, arity := 13, width := 12, source := 1, fixed := false, fullArrow := true  },
  { copies := 4,  value := 17, arity := 17, width := 16, source := 1, fixed := false, fullArrow := true  },
  { copies := 4,  value := 19, arity := 19, width := 18, source := 1, fixed := false, fullArrow := true  },
  { copies := 3,  value := 23, arity := 23, width := 22, source := 1, fixed := false, fullArrow := true  },
  { copies := 3,  value := 29, arity := 29, width := 28, source := 1, fixed := false, fullArrow := true  },
  { copies := 3,  value := 31, arity := 31, width := 30, source := 1, fixed := false, fullArrow := true  },
  { copies := 2,  value := 37, arity := 37, width := 36, source := 1, fixed := false, fullArrow := true  },
  { copies := 2,  value := 41, arity := 41, width := 40, source := 1, fixed := false, fullArrow := true  },
  { copies := 2,  value := 43, arity := 43, width := 42, source := 1, fixed := false, fullArrow := true  },
  { copies := 2,  value := 47, arity := 47, width := 46, source := 1, fixed := false, fullArrow := true  },
  { copies := 2,  value := 53, arity := 53, width := 52, source := 1, fixed := false, fullArrow := true  },
  { copies := 1,  value := 59, arity := 59, width := 58, source := 1, fixed := false, fullArrow := true  },
  { copies := 1,  value := 61, arity := 61, width := 60, source := 1, fixed := false, fullArrow := true  },
  { copies := 1,  value := 67, arity := 67, width := 66, source := 1, fixed := false, fullArrow := true  },
  { copies := 1,  value := 71, arity := 71, width := 70, source := 1, fixed := false, fullArrow := true  },
  { copies := 1,  value := 73, arity := 73, width := 72, source := 1, fixed := false, fullArrow := true  },
  { copies := 1,  value := 79, arity := 79, width := 78, source := 1, fixed := false, fullArrow := true  }
]

def poolB : List CopyGroup := [
  { copies := 3,  value := 7,   arity := 7,  width := 1,  source := 1, fixed := true,  fullArrow := false },
  { copies := 3,  value := 49,  arity := 7,  width := 1,  source := 1, fixed := false, fullArrow := false },
  { copies := 9,  value := 5,   arity := 5,  width := 1,  source := 1, fixed := true,  fullArrow := false },
  { copies := 9,  value := 25,  arity := 5,  width := 1,  source := 1, fixed := true,  fullArrow := false },
  { copies := 2,  value := 125, arity := 5,  width := 4,  source := 1, fixed := false, fullArrow := true  },
  { copies := 29, value := 3,   arity := 3,  width := 1,  source := 1, fixed := true,  fullArrow := false },
  { copies := 14, value := 9,   arity := 3,  width := 2,  source := 1, fixed := false, fullArrow := true  },
  { copies := 7,  value := 11,  arity := 11, width := 10, source := 1, fixed := false, fullArrow := true  },
  { copies := 6,  value := 13,  arity := 13, width := 12, source := 1, fixed := false, fullArrow := true  },
  { copies := 3,  value := 17,  arity := 17, width := 16, source := 1, fixed := false, fullArrow := true  }
]

def largeRepairPrimes : List Nat := [97, 101, 103, 107, 109, 113]
def outer42Pieces : List Nat := [1, 1, 1, 1, 2, 10]
def sixth42Parts : List Nat := [2, 6, 2]
def sumNats (xs : List Nat) : Nat := xs.foldl (fun a b => a + b) 0

/- Cells 0..3 are the first four outer pieces, 4..5 split the fifth,
   and 6..15 are the 5-by-2 refinement of the sixth.  This table is the
   finite incidence certificate, not merely a count of available sets. -/
def repairAssignment : List (String × List Nat) := [
  ("C44_R42_1", [0]), ("C44_R42_2", [1]),
  ("C44_R42_3", [2]), ("C44_R42_4", [3]),
  ("C44_R42_5A", [4]), ("C44_R42_5B", [5]),
  ("C44_R42_6", [12, 13]),
  ("C44_Q97", [6]), ("C44_Q101", [7]), ("C44_Q103", [8]),
  ("C44_Q107", [9]), ("C44_Q109", [10]), ("C44_Q113", [11]),
  ("prior", [14]), ("C44_Q89", [15])
]
def repairCells : List Nat := repairAssignment.flatMap Prod.snd

def checkUpgrade44Relative : Bool :=
  checkRecipeFrom 4 poolA && poolCount 4 poolA == 112 &&
  checkRecipeFrom 3 poolB && poolCount 3 poolB == 88 &&
  largeRepairPrimes.all (fun q => decide (q - 1 <= poolCount 4 poolA)) &&
  89 - 1 == poolCount 3 poolB &&
  outer42Pieces.length == 6 && sumNats outer42Pieces == 16 &&
  sixth42Parts.length == 3 && sumNats sixth42Parts == 10 &&
  repairAssignment.length == 15 && repairCells.length == 16 &&
  repairCells.eraseDups.length == 16 &&
  repairCells.all (fun i => decide (i < 16)) &&
  7 + largeRepairPrimes.length + 1 == 14 &&
  41 + 1 == 43 - 1 && 41 - 1 == 40 &&
  88 + 38 == 127 - 1

theorem upgrade44_relative_checked : checkUpgrade44Relative = true := by decide

)LEAN";
}

inline std::string natList(const std::vector<unsigned long long>&a){
  std::ostringstream out;out<<'[';
  for(size_t i=0;i<a.size();++i){if(i)out<<", ";out<<a[i];}
  return out.str()+']';
}

inline const char*kind(macro_proof::Kind k){
  if(k==macro_proof::Kind::Structural)return ".structural";
  if(k==macro_proof::Kind::Arrow)return ".arrow";
  return ".bridge";
}

inline std::string macroCertificate(const macro_proof::Construction&c,
  const std::string&name_space,const std::string&command,
  const std::string&unchecked_boundary,const std::string&extra={}){
  std::map<unsigned long long,size_t>memo;std::set<unsigned long long>active;
  std::function<size_t(unsigned long long)>rank=[&](unsigned long long p){
    if(auto i=memo.find(p);i!=memo.end())return i->second;
    if(!active.insert(p).second)throw std::runtime_error("Lean 导出时发现循环依赖");
    size_t answer=0;const auto&m=c.module.at(p);
    for(auto q:m.child)answer=std::max(answer,rank(q)+1);
    active.erase(p);return memo[p]=answer;
  };
  for(const auto&[p,m]:c.module)(void)m,rank(p);

  std::ostringstream out;
  out<<"import Std\n\n"
    <<"/- Generated by covering "<<command<<".\n"
    <<"   Kernel-checked here: the .cproof capacity/hole/dependency layer.\n"
    <<"   Not yet kernel-checked here: "<<unchecked_boundary<<". -/\n\n"
    <<"namespace "<<name_space<<"\n\n"
    <<"inductive ModuleKind where\n  | structural | arrow | bridge\n"
    <<"deriving BEq, Repr\n\n"
    <<"structure Module where\n"
    <<"  prime : Nat\n  need : Nat\n  available : Nat\n"
    <<"  openCount : Nat\n  rankHeight : Nat\n"
    <<"  kind : ModuleKind\n"
    <<"  closes : Bool\n"
    <<"  children : List Nat\n"
    <<"deriving BEq, Repr\n\n"
    <<"structure Hole where\n  parent : Nat\n  closer : Nat\n  count : Nat\n"
    <<"deriving BEq, Repr\n\n"
    <<"def minimum : Nat := "<<c.minimum<<"\n"
    <<"def xPolicy : String := \""<<c.x_policy<<"\"\n"
    <<"def roots : List Nat := "<<natList(c.root)<<"\n\n"
    <<"def modules : List Module := [\n";
  size_t at=0;
  for(const auto&[p,m]:c.module){
    out<<"  { prime := "<<p<<", need := "<<m.need<<", available := "<<m.have
      <<", openCount := "<<m.open<<", rankHeight := "<<memo[p]<<", kind := "<<kind(m.kind)
      <<", closes := "<<(m.closes?"true":"false")<<", children := "<<natList(m.child)<<" }";
    out<<(++at<c.module.size()?",\n":"\n");
  }
  out<<"]\n\n"
    <<"def holes : List Hole := [\n";
  at=0;
  for(const auto&[name,h]:c.hole){(void)name;
    out<<"  { parent := "<<h.parent<<", closer := "<<h.closer<<", count := "<<h.count<<" }";
    out<<(++at<c.hole.size()?",\n":"\n");
  }
  out<<"]\n\n"
    <<R"LEAN(def module? (p : Nat) : Option Module :=
  modules.find? (fun m => m.prime == p)

def holeCount (p : Nat) : Nat :=
  holes.foldl (fun total h => if h.parent == p then total + h.count else total) 0

def checkCapacity (m : Module) : Bool :=
  match m.kind with
  | .structural => true
  | .arrow =>
      (m.need == m.prime - 1) && decide (m.need <= m.available + m.openCount) &&
      (m.openCount == 0 || (m.closes && !m.children.isEmpty))
  | .bridge => decide (m.need <= m.available)

def checkChild (m : Module) (p : Nat) : Bool :=
  match module? p with
  | none => false
  | some child => decide (child.rankHeight < m.rankHeight)

def checkHole (h : Hole) : Bool :=
  (h.count != 0) && (module? h.parent).isSome && (module? h.closer).isSome &&
  match module? h.parent with
  | none => false
  | some parent => parent.children.contains h.closer

def checkHoleInterface (m : Module) : Bool :=
  match m.kind with
  | .arrow =>
      (holeCount m.prime == m.openCount) && m.children.all (fun q =>
        holes.any (fun h => h.parent == m.prime && h.closer == q))
  | .structural =>
      holeCount m.prime == 0 ||
        (holes.filter (fun h => h.parent == m.prime)).all
          (fun h => m.children.contains h.closer) &&
        m.children.all (fun q =>
          holes.any (fun h => h.parent == m.prime && h.closer == q))
  | .bridge => holeCount m.prime == 0

def visit : Nat -> List Nat -> List Nat -> List Nat
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | fuel + 1, p :: rest, seen =>
      if seen.contains p then visit fuel rest seen
      else
        match module? p with
        | none => visit fuel rest (p :: seen)
        | some m => visit fuel (m.children ++ rest) (p :: seen)

def reachable : List Nat := visit 256 roots []

def checkMacro : Bool :=
  (minimum == )LEAN"<<c.minimum<<R"LEAN() && (xPolicy == "prior-context") &&
  modules.all (fun m =>
    checkCapacity m && checkHoleInterface m && m.children.all (checkChild m)) &&
  holes.all checkHole && modules.all (fun m => reachable.contains m.prime)

theorem cproof_checked : checkMacro = true := by decide

)LEAN"<<extra<<"end "<<name_space<<"\n";
  return out.str();
}

inline std::string nielsenMacro(const macro_proof::Construction&c){
  return macroCertificate(c,"Cover40","--40-lean",
    "the 1,263,392-cone MDD and concrete global residues");
}

}//namespace lean_export
