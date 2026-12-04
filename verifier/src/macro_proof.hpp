#pragma once
/*
大型构造的宏观证明脚本。

这一层检查论文式证明中最容易抄错、也最适合人类阅读的部分：
  - 使用了哪些外层素数；
  - q↑ 需要 q-1 个输入，正文实际构造了多少；
  - 哪些模块只完成了一部分，后来由哪些模块闭合；
  - 依赖图是否有限、无环且全部可达；
  - 最小模与有限化辅助数的声明是否自洽。

它不是 Box/MDD 证书的替代品。宏观脚本通过时输出 MACRO_PROOF，只有实际
前缀/深度资源也进入 finite_box/MDD 或递归有限化内核后才可输出 FINITE_COVER。
*/
#include<bits/stdc++.h>
#include"covering.hpp"

namespace macro_proof{

enum class Kind{Structural,Arrow,Bridge};

struct Module{
  unsigned long long prime=0,need=0,have=0,open=0;
  std::string section,interface;
  Kind kind=Kind::Structural;
  bool closes=0;
  std::vector<unsigned long long>child;
  std::vector<std::string>witness;
};

struct Hole{
  std::string name;
  unsigned long long parent=0,closer=0,count=0;
};

struct Construction{
  std::string name,citation,finiteization,x_policy;
  unsigned long long minimum=0,retained_witness=0,compact_terminator=0;
  std::vector<unsigned long long>explicit_primes,removed_moduli,root;
  std::map<unsigned long long,Module>module;
  std::map<std::string,Hole>hole;
  std::string source;
};

inline std::string trim(std::string s){
  while(!s.empty()&&std::isspace((unsigned char)s.front()))s.erase(s.begin());
  while(!s.empty()&&std::isspace((unsigned char)s.back()))s.pop_back();
  return s;
}

inline std::vector<unsigned long long>numbers(std::string s){
  for(char&c:s)if(c==','||c==';')c=' ';
  std::istringstream in(s);std::vector<unsigned long long>ans;std::string x;
  while(in>>x){
    if(!std::all_of(x.begin(),x.end(),[](unsigned char c){return std::isdigit(c);}))
      throw std::runtime_error("[宏观证明] 需要整数列表: "+x);
    ans.push_back(std::stoull(x));
  }
  return ans;
}

inline std::vector<std::string>words(std::string s){
  for(char&c:s)if(c==','||c==';')c=' ';
  std::istringstream in(s);std::vector<std::string>ans;std::string x;
  while(in>>x)ans.push_back(x);
  return ans;
}

inline Kind kind(const std::string&s){
  if(s=="structural")return Kind::Structural;
  if(s=="arrow")return Kind::Arrow;
  if(s=="bridge")return Kind::Bridge;
  throw std::runtime_error("[宏观证明] 未知模块类型: "+s);
}

inline std::string show(Kind k){
  if(k==Kind::Structural)return "structural";
  if(k==Kind::Arrow)return "arrow";
  return "bridge";
}

inline Construction parse(const std::string&source){
  Construction ans;ans.source=source;std::istringstream in(source);std::string line;size_t lineno=0;
  while(std::getline(in,line)){
    ++lineno;size_t comment=line.find('#');if(comment!=std::string::npos)line.resize(comment);
    line=trim(line);if(line.empty())continue;
    size_t space=line.find_first_of(" \t");std::string command=space==std::string::npos?line:line.substr(0,space);
    std::string rest=space==std::string::npos?"":trim(line.substr(space+1));
    try{
      if(command=="name")ans.name=rest;
      else if(command=="citation")ans.citation=rest;
      else if(command=="minimum")ans.minimum=std::stoull(rest);
      else if(command=="retained_witness")ans.retained_witness=std::stoull(rest);
      else if(command=="compact_terminator")ans.compact_terminator=std::stoull(rest);
      else if(command=="finiteization")ans.finiteization=rest;
      else if(command=="x_policy")ans.x_policy=rest;
      else if(command=="explicit_primes")ans.explicit_primes=numbers(rest);
      else if(command=="removed_moduli")ans.removed_moduli=numbers(rest);
      else if(command=="root")ans.root=numbers(rest);
      else if(command=="module"){
        std::istringstream row(rest);std::string p;row>>p;Module m;m.prime=std::stoull(p);std::string field;
        while(row>>field){
          size_t equal=field.find('=');if(equal==std::string::npos)
            throw std::runtime_error("module 字段需要 key=value: "+field);
          std::string key=field.substr(0,equal),value=field.substr(equal+1);
          if(key=="section")m.section=value;
          else if(key=="kind")m.kind=kind(value);
          else if(key=="interface")m.interface=value;
          else if(key=="need")m.need=std::stoull(value);
          else if(key=="have")m.have=std::stoull(value);
          else if(key=="open")m.open=std::stoull(value);
          else if(key=="closes")m.closes=std::stoull(value)!=0;
          else if(key=="children")m.child=value=="-"?std::vector<unsigned long long>{}:numbers(value);
          else if(key=="witness")m.witness=value=="-"?std::vector<std::string>{}:words(value);
          else throw std::runtime_error("未知 module 字段: "+key);
        }
        if(!ans.module.emplace(m.prime,std::move(m)).second)
          throw std::runtime_error("重复 module: "+p);
      }else if(command=="hole"){
        std::istringstream row(rest);Hole h;row>>h.name;std::string field;
        while(row>>field){
          size_t equal=field.find('=');if(equal==std::string::npos)
            throw std::runtime_error("hole 字段需要 key=value: "+field);
          std::string key=field.substr(0,equal),value=field.substr(equal+1);
          if(key=="parent")h.parent=std::stoull(value);
          else if(key=="closer")h.closer=std::stoull(value);
          else if(key=="count")h.count=std::stoull(value);
          else throw std::runtime_error("未知 hole 字段: "+key);
        }
        if(h.name.empty()||!ans.hole.emplace(h.name,h).second)
          throw std::runtime_error("空或重复 hole: "+h.name);
      }else throw std::runtime_error("未知命令: "+command);
    }catch(const std::exception&e){
      throw std::runtime_error("[宏观证明] 第 "+std::to_string(lineno)+" 行: "+e.what());
    }
  }
  return ans;
}

struct Audit{
  bool metadata=1,prime_list=1,capacity=1,graph=1,finite=1;
  size_t capacity_checked=0;
  std::vector<std::string>error;
  inline bool ok()const{return metadata&&prime_list&&capacity&&graph&&finite;}
};

inline std::vector<unsigned long long>primesThrough(unsigned long long n){
  std::vector<unsigned long long>ans;
  for(unsigned long long p=2;p<=n;++p)if(isPrime(p))ans.push_back(p);
  return ans;
}

inline Audit audit(const Construction&c){
  Audit ans;auto fail=[&](bool&part,const std::string&why){part=0;ans.error.push_back(why);};
  if(c.name.empty()||c.citation.empty()||!c.minimum)fail(ans.metadata,"缺少 name/citation/minimum");
  if(c.retained_witness!=c.minimum)fail(ans.metadata,"最小保留模见证不等于 minimum");
  for(auto m:c.removed_moduli)if(m>=c.minimum)
    fail(ans.metadata,"removed_moduli 中含不小于 minimum 的数 "+std::to_string(m));

  unsigned long long last_explicit=c.explicit_primes.empty()?0:c.explicit_primes.back();
  auto expected=primesThrough(last_explicit);
  if(!last_explicit||c.explicit_primes!=expected)
    fail(ans.prime_list,"explicit_primes 必须是从 2 到其末项的完整素数表");
  if(!isPrime(c.compact_terminator)||c.compact_terminator<=last_explicit)
    fail(ans.finite,"compact_terminator 必须是大于最大显式素数的新素数");
  if(c.finiteization!="universal-tail-lemma")
    fail(ans.finite,"有限化策略必须是 universal-tail-lemma");
  if(c.x_policy!="prior-context")
    fail(ans.metadata,"x_policy 必须是 prior-context");

  std::set<unsigned long long>declared(c.explicit_primes.begin(),c.explicit_primes.end());
  for(auto p:c.explicit_primes)if(!c.module.count(p))
    fail(ans.graph,"缺少素数 "+std::to_string(p)+" 的 module");
  for(const auto&[p,m]:c.module){
    if(!declared.count(p))fail(ans.graph,"module 使用了 explicit_primes 外的素数 "+std::to_string(p));
    if(m.kind==Kind::Arrow){
      ++ans.capacity_checked;
      if(m.need!=p-1)fail(ans.capacity,"Section "+m.section+" 的 "+std::to_string(p)+"↑ need 不等于 p-1");
      if(m.have+m.open<m.need)fail(ans.capacity,"Section "+m.section+" 的输入账不平");
      if(!m.open&&m.have<m.need)fail(ans.capacity,"Section "+m.section+" 未填满");
      if(m.open&&(!m.closes||m.child.empty()))
        fail(ans.capacity,"Section "+m.section+" 有 open 输入却没有闭合依赖");
    }else if(m.kind==Kind::Bridge){
      ++ans.capacity_checked;
      if(m.have<m.need)fail(ans.capacity,"Section "+m.section+" 的 bridge 容量不足");
    }
    for(auto q:m.child)if(!c.module.count(q))
      fail(ans.graph,"module "+std::to_string(p)+" 指向未声明 module "+std::to_string(q));
    if(m.witness.empty())fail(ans.metadata,"module "+std::to_string(p)+" 缺少 AST witness");
    if(m.interface!="structural"&&m.interface!="full"&&m.interface!="root-open"&&
       m.interface!="nested-open"&&m.interface!="bridge")
      fail(ans.metadata,"module "+std::to_string(p)+" 的 interface 无效");
  }

  std::map<unsigned long long,unsigned long long>hole_count;
  std::map<unsigned long long,std::set<unsigned long long>>hole_closer;
  for(const auto&[name,h]:c.hole){
    if(!h.count)fail(ans.graph,"hole "+name+" 的 count 必须为正");
    if(!c.module.count(h.parent))fail(ans.graph,"hole "+name+" 的 parent 未声明");
    if(!c.module.count(h.closer))fail(ans.graph,"hole "+name+" 的 closer 未声明");
    hole_count[h.parent]+=h.count;hole_closer[h.parent].insert(h.closer);
  }
  for(const auto&[p,m]:c.module){
    if(m.kind==Kind::Arrow&&hole_count[p]!=m.open)
      fail(ans.graph,"module "+std::to_string(p)+" 的具名洞数与 open 不等");
    std::set<unsigned long long>declared_child(m.child.begin(),m.child.end());
    if(m.kind==Kind::Arrow&&hole_closer[p]!=declared_child)
      fail(ans.graph,"module "+std::to_string(p)+" 的具名洞 closer 与 children 不等");
    if(m.kind==Kind::Structural&&hole_count[p]&&hole_closer[p]!=declared_child)
      fail(ans.graph,"structural module "+std::to_string(p)+
        " 的环境洞 closer 与 children 不等");
  }

  std::map<unsigned long long,int>color;std::set<unsigned long long>reachable;
  std::function<void(unsigned long long)>dfs=[&](unsigned long long p){
    if(color[p]==1){fail(ans.graph,"依赖图有环，回到 "+std::to_string(p));return;}
    if(color[p]==2)return;
    color[p]=1;reachable.insert(p);
    auto it=c.module.find(p);if(it!=c.module.end())for(auto q:it->second.child)dfs(q);
    color[p]=2;
  };
  for(auto p:c.root){if(!c.module.count(p))fail(ans.graph,"root 引用未声明 module "+std::to_string(p));else dfs(p);}
  for(auto p:c.explicit_primes)if(!reachable.count(p))fail(ans.graph,"module "+std::to_string(p)+" 无法从 root 到达");

  std::map<unsigned long long,bool>resolved;
  std::function<bool(unsigned long long)>solve=[&](unsigned long long p){
    if(resolved.count(p))return resolved[p];
    const Module&m=c.module.at(p);
    bool child=std::all_of(m.child.begin(),m.child.end(),[&](auto q){return solve(q);});
    bool own=m.kind==Kind::Structural?(!m.child.empty()||p==2):m.have>=m.need;
    if(m.open)own=m.closes&&child;
    else if(!m.child.empty())own=own&&child;
    return resolved[p]=own;
  };
  for(auto p:c.root)if(!solve(p))fail(ans.graph,"root module "+std::to_string(p)+" 未闭合");
  return ans;
}

inline void report(const Construction&c,const Audit&a){
  std::cout<<"构造: "<<c.name<<"\n来源: "<<c.citation<<"\n"
    <<"最小模: "<<c.minimum<<"（保留见证 "<<c.retained_witness<<"）\n"
    <<"显式素数: 2.."<<(c.explicit_primes.empty()?0:c.explicit_primes.back())
    <<"，共 "<<c.explicit_primes.size()<<" 个\n"
    <<"统一收尾新素数: p="<<c.compact_terminator<<"\n"
    <<"有限化策略声明: covering.md 的统一收尾引理\n\n";
  std::cout<<"Section   q    类型          已有/需要  待闭合  后继\n";
  for(const auto&[p,m]:c.module){
    std::cout<<std::left<<std::setw(10)<<m.section<<std::right<<std::setw(3)<<p<<"    "
      <<std::left<<std::setw(12)<<show(m.kind)<<std::right;
    if(m.kind==Kind::Structural)std::cout<<"      -      ";
    else std::cout<<std::setw(4)<<m.have<<'/'<<std::setw(4)<<m.need<<"  ";
    std::cout<<std::setw(4)<<m.open<<"    ";
    for(size_t i=0;i<m.child.size();++i){if(i)std::cout<<',';std::cout<<m.child[i];}
    std::cout<<'\n';
  }
  std::cout<<"\n元数据: "<<(a.metadata?"通过":"失败")
    <<"\n素数表: "<<(a.prime_list?"通过":"失败")
    <<"\n输入容量: "<<(a.capacity?"通过":"失败")<<"（检查 "<<a.capacity_checked<<" 个数值模块）"
    <<"\n依赖闭合: "<<(a.graph?"通过":"失败")
    <<"\n具名相对洞: "<<c.hole.size()<<" 组，x 策略="<<c.x_policy
    <<"\n有限化策略声明: "<<(a.finite?"受支持":"失败")<<"\n";
  for(const auto&e:a.error)std::cout<<"  - "<<e<<'\n';
  std::cout<<"结论: "<<(a.ok()?"VALID_MACRO_PROOF":"INVALID_MACRO_PROOF")<<"\n"
    <<"边界: 这证明论文逐节输入账与闭合图自洽；实际前缀和全局模向量仍须由 Box/递归资源证书检查。\n";
}

}//namespace macro_proof
