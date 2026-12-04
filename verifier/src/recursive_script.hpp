#pragma once
/*
大型递归表达式的轻量宏层。

Nielsen 的正文会反复使用同一组输入，例如 A、11↑(*)、13↑(*)。把这些结构
机械复制几十遍既难读也容易抄错，所以文件允许：

  let TWO = 2↑;
  let THREE = 3↑(1,$TWO);
  cover = 5↑(1,$TWO,$THREE,0)+...;

$NAME 只做无损的文本宏展开，展开后仍交给 covering.hpp 的同一个 Parser；
它没有第二套树语义。宏依赖可以向前引用，但循环定义和未定义名字会被拒绝。
普通的单个表达式仍可直接输入，不必写 cover=。
*/
#include<bits/stdc++.h>
#include"covering.hpp"
#include"compact_notation.hpp"

namespace recursive_script{

struct Script{
  std::map<std::string,std::string>definition;
  std::set<std::string>assumption;
  std::string cover,expanded;
  inline bool complete()const{return assumption.empty();}
};

inline std::string trim(std::string s){
  while(!s.empty()&&std::isspace((unsigned char)s.front()))s.erase(s.begin());
  while(!s.empty()&&std::isspace((unsigned char)s.back()))s.pop_back();
  return s;
}

inline bool nameStart(unsigned char c){return std::isalpha(c)||c=='_';}
inline bool nameChar(unsigned char c){return std::isalnum(c)||c=='_';}

inline std::string withoutComments(const std::string&source){
  std::istringstream in(source);std::ostringstream out;std::string line;
  while(std::getline(in,line)){
    size_t p=line.find('#');if(p!=std::string::npos)line.resize(p);
    out<<line<<'\n';
  }
  return out.str();
}

inline Script read(const std::string&source,bool expand=1){
  Script ans;std::string clean=withoutComments(source);
  bool has_script=clean.find("let ")!=std::string::npos||
    clean.find("list ")!=std::string::npos||
    clean.find("assume ")!=std::string::npos||clean.find("cover")!=std::string::npos;
  if(!has_script){ans.cover=source;ans.expanded=source;return ans;}
  clean=compact_notation::expand(clean);

  size_t begin=0;
  while(begin<clean.size()){
    size_t end=clean.find(';',begin);
    if(end==std::string::npos){
      if(trim(clean.substr(begin)).empty())break;
      throw std::runtime_error("[递归脚本] 每条 let/cover 语句必须以 ; 结束");
    }
    std::string statement=trim(clean.substr(begin,end-begin));begin=end+1;
    if(statement.empty())continue;
    size_t equal=statement.find('=');
    if(equal==std::string::npos)throw std::runtime_error("[递归脚本] 语句缺少 =");
    std::string left=trim(statement.substr(0,equal)),right=trim(statement.substr(equal+1));
    bool assumed=left.rfind("assume ",0)==0;
    if(left.rfind("let ",0)==0||assumed){
      std::string name=trim(left.substr(assumed?7:4));
      if(name.empty()||!nameStart((unsigned char)name[0])||
        !std::all_of(name.begin()+1,name.end(),[](unsigned char c){return nameChar(c);}))
        throw std::runtime_error("[递归脚本] 非法宏名: "+name);
      if(right.empty())throw std::runtime_error("[递归脚本] 宏 "+name+" 没有表达式");
      if(!ans.definition.emplace(name,right).second)
        throw std::runtime_error("[递归脚本] 重复定义: "+name);
      if(assumed)ans.assumption.insert(name);
    }else if(left=="cover"){
      if(!ans.cover.empty())throw std::runtime_error("[递归脚本] cover 只能定义一次");
      ans.cover=right;
    }else throw std::runtime_error("[递归脚本] 只支持 let/assume NAME=...; 或 cover=...;");
  }
  if(ans.cover.empty())throw std::runtime_error("[递归脚本] 缺少 cover=...;");
  if(!expand)return ans;//Nielsen 前端直接共享 AST，不能把大型证明 DAG 先展开成指数长文本。

  std::map<std::string,std::string>done;std::set<std::string>active;
  std::function<std::string(const std::string&)>expandText;
  std::function<std::string(const std::string&)>expandName=[&](const std::string&name)->std::string{
    if(auto i=done.find(name);i!=done.end())return i->second;
    auto i=ans.definition.find(name);
    if(i==ans.definition.end())throw std::runtime_error("[递归脚本] 未定义宏: $"+name);
    if(!active.insert(name).second)throw std::runtime_error("[递归脚本] 宏定义有环: $"+name);
    std::string value=expandText(i->second);active.erase(name);
    if(value.size()>64ull*1024*1024)throw std::runtime_error("[递归脚本] 宏展开超过 64 MiB");
    return done[name]=value;
  };
  expandText=[&](const std::string&text)->std::string{
    std::string out;
    for(size_t i=0;i<text.size();){
      if(text[i]!='$'){out+=text[i++];continue;}
      size_t j=i+1;
      if(j==text.size()||!nameStart((unsigned char)text[j]))
        throw std::runtime_error("[递归脚本] $ 后需要宏名");
      ++j;while(j<text.size()&&nameChar((unsigned char)text[j]))++j;
      out+=expandName(text.substr(i+1,j-i-1));i=j;
    }
    return out;
  };
  ans.expanded=expandText(ans.cover);return ans;
}

inline Fp parse(const std::string&source,Script*out=nullptr){
  Script script=read(source);Parser parser(script.expanded);auto forest=parser.parse();
  if(out)*out=std::move(script);
  return forest;
}

}//namespace recursive_script
