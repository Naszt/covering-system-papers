#pragma once
// 有序输入池的无损书写层；输出仅含原来的 let/assume/cover 和普通表达式。
// 不展开 $NAME，因此不会把共享证明 DAG 展开成指数长文本。
#include<bits/stdc++.h>

namespace compact_notation{
using List=std::vector<std::string>;
inline std::string trim(std::string s){
  auto a=s.find_first_not_of(" \t\r\n"),b=s.find_last_not_of(" \t\r\n");
  return a==std::string::npos?"":s.substr(a,b-a+1);
}
[[noreturn]] inline void fail(const std::string&s){throw std::runtime_error("[简写记号] "+s);}
inline bool nameChar(unsigned char c){return std::isalnum(c)||c=='_';}
inline bool validName(const std::string&s){return !s.empty()&&
  (std::isalpha((unsigned char)s[0])||s[0]=='_')&&
  std::all_of(s.begin(),s.end(),[](unsigned char c){return nameChar(c);});}
inline constexpr size_t itemLimit=100000,byteLimit=64ull*1024*1024;
inline size_t number(const std::string&text){
  std::string s=trim(text);size_t n=0;
  if(s.empty())fail("需要非负整数");
  for(unsigned char c:s){if(!std::isdigit(c)||n>(itemLimit-(c-'0'))/10)
      fail("数量非法或超过 100000: "+s);
    n=n*10+c-'0';}
  return n;
}
inline size_t closeAt(const std::string&s,size_t p){
  std::string stack;
  for(size_t i=p;i<s.size();++i){char c=s[i];
    if(c=='('||c=='['||c=='{')stack+=c;
    else if(c==')'||c==']'||c=='}'){
      if(stack.empty()||stack.back()!=(c==')'?'(':c==']'?'[':'{'))fail("括号不匹配");
      stack.pop_back();if(stack.empty())return i;
    }
  }
  fail("括号未闭合");
}
inline List split(const std::string&s){
  List out;size_t start=0;
  for(size_t i=0;i<s.size();++i){
    if(s[i]=='('||s[i]=='['||s[i]=='{')i=closeAt(s,i);
    else if(s[i]==')'||s[i]==']'||s[i]=='}')fail("多余右括号");
    else if(s[i]==','){out.push_back(trim(s.substr(start,i-start)));start=i+1;}
  }
  if(!s.empty())out.push_back(trim(s.substr(start)));
  return out;
}
inline std::string join(const List&items){
  std::string out;
  for(size_t i=0;i<items.size();++i){if(i)out+=',';out+=items[i];
    if(out.size()>byteLimit)fail("展开超过 64 MiB");}
  return out;
}
inline std::pair<size_t,size_t>range(const std::string&s){
  auto colon=s.find(':');
  size_t a=number(s.substr(0,colon)),b=colon==std::string::npos?a:number(s.substr(colon+1));
  if(!a||b<a)fail("下标从 1 开始，区间必须递增");
  return {a,b};
}

class Expander{
  std::map<std::string,std::string>pools;
  std::map<std::string,List>cache;
  std::set<std::string>active;
  size_t depth=0;
  struct Guard{size_t&n;explicit Guard(size_t&n):n(n){if(++n>256)fail("嵌套超过 256 层");}~Guard(){--n;}};
  static void append(List&to,const List&from){
    if(to.size()+from.size()>itemLimit)fail("输入池超过 100000 项");
    to.insert(to.end(),from.begin(),from.end());
  }
  List pool(const std::string&name){
    if(auto i=cache.find(name);i!=cache.end())return i->second;
    auto i=pools.find(name);if(i==pools.end())fail("未定义输入池: @"+name);
    if(!active.insert(name).second)fail("输入池定义有环: @"+name);
    List value=sequence(i->second);active.erase(name);cache[name]=value;return value;
  }
  // 成功时消耗一个列表记号；普通标量不消耗任何字符。
  bool listAt(const std::string&s,size_t&pos,List&out){
    size_t begin=pos;
    if(pos<s.size()&&s[pos]=='@'){
      size_t a=++pos;while(pos<s.size()&&nameChar((unsigned char)s[pos]))++pos;
      std::string name=s.substr(a,pos-a);if(!validName(name))fail("@ 后需要输入池名");
      while(pos<s.size()&&std::isspace((unsigned char)s[pos]))++pos;
      bool sliced=pos<s.size()&&s[pos]=='[';size_t lo=0,hi=0;
      if(sliced){size_t end=closeAt(s,pos);std::tie(lo,hi)=range(s.substr(pos+1,end-pos-1));pos=end+1;}
      if(pools.count(name)){
        auto values=pool(name);
        if(!sliced)out=std::move(values);
        else{if(hi>values.size())fail("输入池切片越界: @"+name);
          out=List(values.begin()+lo-1,values.begin()+hi);}
      }else{
        if(!sliced)fail("具名子式序列需要区间: @"+name+"[i:j]");
        for(size_t i=lo;i<=hi;++i)out.push_back("$"+name+"_"+std::to_string(i));
      }
      return true;
    }
    if(begin&&nameChar((unsigned char)s[begin-1]))return false;
    std::string op;
    for(const std::string candidate:{"qcm","map","repeat","sum"})
      if(s.compare(pos,candidate.size(),candidate)==0){op=candidate;break;}
    if(op.empty())return false;
    size_t p=pos+op.size();while(p<s.size()&&std::isspace((unsigned char)s[p]))++p;
    if(p==s.size()||s[p]!='(')return false;
    size_t end=closeAt(s,p);auto args=split(s.substr(p+1,end-p-1));pos=end+1;
    if(op=="sum"){
      if(args.size()!=1)fail("sum(输入池) 需要一个参数");
      auto values=sequence(args[0]);if(values.empty())fail("sum 需要至少一项");
      std::string value="(";
      for(size_t i=0;i<values.size();++i){if(i)value+='+';value+="("+values[i]+")";
        if(value.size()>byteLimit)fail("展开超过 64 MiB");}
      out={value+")"};return true;
    }
    if(op=="repeat"){
      if(args.size()!=2||args[0].empty())fail("repeat(表达式, 次数) 需要两个参数");
      size_t count=number(args[1]);if(!count)fail("repeat 次数必须为正数");
      out.assign(count,scalar(args[0]));return true;
    }
    if(op=="map"){
      if(args.size()!=2||std::count(args[0].begin(),args[0].end(),'?')!=1)
        fail("map(模板, 输入池) 的模板必须恰含一个 ?");
      auto values=sequence(args[1]);
      for(const auto&v:values){std::string t=args[0];t.replace(t.find('?'),1,"("+v+")");
        out.push_back(scalar(t));}
      return true;
    }
    if(args.size()!=3&&args.size()!=4)fail("qcm(q或q↑, 组数, 输入池[, 前置x数]) 参数不完整");
    bool slots=args.size()==4&&!args[3].empty()&&args[3].front()=='[';
    size_t count=number(args[1]),prefix=args.size()==4&&!slots?number(args[3]):0;
    List values=sequence(args[2]);
    if(!count||values.empty()||values.size()%count)fail("qcm 输入数必须是正组数的整数倍");
    // 仅允许分叉头，容量与素数幂条件仍由原 Parser 检查。
    std::string head=trim(args[0]);size_t digits=0;
    while(digits<head.size()&&std::isdigit((unsigned char)head[digits]))++digits;
    std::string tail=head.substr(digits);
    if(!digits||number(head.substr(0,digits))<2||
      (!tail.empty()&&tail!="↑"&&tail!="^"&&tail!="\\uparrow"))fail("qcm 首参数必须是 q 或 q↑");
    size_t width=values.size()/count;if(prefix+width>itemLimit)fail("qcm 输入过多");
    if(slots){auto positions=sequence(args[3]);
      if(positions.size()!=width)fail("qcm 指定分支数必须等于每组输入数");
      size_t base=number(head.substr(0,digits)),radix=base;
      if(!tail.empty()){for(size_t p=2;p<=base/p;++p)if(base%p==0){radix=p;break;}--radix;}
      std::vector<size_t>at;std::set<size_t>seen;
      for(const auto&s:positions){auto n=number(s);
        if(n>=radix||!seen.insert(n).second)fail("qcm 指定分支越界或重复");at.push_back(n);}
      for(size_t i=0;i<count;++i){List row(radix,"x");
        for(size_t j=0;j<width;++j)row[at[j]]=values[i*width+j];
        out.push_back(head+"("+join(row)+")");}
      return true;
    }
    for(size_t i=0;i<count;++i){List row(prefix,"x");
      row.insert(row.end(),values.begin()+i*width,values.begin()+(i+1)*width);
      out.push_back(head+"("+join(row)+")");}
    return true;
  }
  List sequence(std::string text){
    Guard guard(depth);text=trim(text);
    if(text.empty())fail("缺少输入池");
    if(text[0]=='['){size_t end=closeAt(text,0);if(end+1!=text.size())fail("列表后有多余内容");
      text=text.substr(1,text.size()-2);}
    List out;
    for(const auto&part:split(text)){
      size_t pos=0;List values;
      if(listAt(part,pos,values)){
        if(!trim(part.substr(pos)).empty())fail("列表记号后有多余内容");append(out,values);
      }else append(out,List{scalar(part)});
    }
    if(out.empty())fail("输入池不能为空");
    return out;
  }
  std::string scalar(const std::string&s){
    Guard guard(depth);std::string out;
    for(size_t i=0;i<s.size();){List values;size_t begin=i;
      if(listAt(s,i,values)){
        // 列表占完整输入位置；不能把 2·@A 错展成只乘第一项。
        if(s.compare(begin,3,"sum")!=0){
          size_t left=begin,right=i;
          while(left&&std::isspace((unsigned char)s[left-1]))--left;
          while(right<s.size()&&std::isspace((unsigned char)s[right]))++right;
          if((left&&s[left-1]!='('&&s[left-1]!=',')||
            (right<s.size()&&s[right]!=')'&&s[right]!=','))
            fail("列表必须占完整输入位置；逐项运算请使用 map");
        }
        out+=join(values);
      }else out+=s[i++];
      if(out.size()>byteLimit)fail("展开超过 64 MiB");}
    return out;
  }
public:
  std::string expand(const std::string&source){
    List statements;size_t start=0;
    while(start<source.size()){
      size_t end=source.find(';',start);
      if(end==std::string::npos){if(!trim(source.substr(start)).empty())fail("语句必须以 ; 结束");break;}
      std::string statement=trim(source.substr(start,end-start));start=end+1;
      if(statement.empty())continue;
      if(statement.rfind("list ",0)==0){
        size_t eq=statement.find('=');if(eq==std::string::npos)fail("list 缺少 =");
        std::string name=trim(statement.substr(5,eq-5));if(!validName(name))fail("非法输入池名");
        if(!pools.emplace(name,trim(statement.substr(eq+1))).second)fail("重复输入池: "+name);
      }else statements.push_back(statement);
    }
    for(const auto&[name,value]:pools)pool(name); // 未使用的循环与越界也不静默接受。
    std::string out;
    for(const auto&statement:statements){
      size_t eq=statement.find('=');if(eq==std::string::npos)fail("语句缺少 =");
      std::string left=trim(statement.substr(0,eq)),right=trim(statement.substr(eq+1));
      size_t bracket=left.find('[');
      if(bracket!=std::string::npos){
        bool assumed=left.rfind("assume ",0)==0;
        size_t prefix=assumed?7:4;
        if(!assumed&&left.rfind("let ",0)!=0)fail("批量定义需要 let 或 assume");
        std::string name=trim(left.substr(prefix,bracket-prefix));
        if(!validName(name)||closeAt(left,bracket)+1!=left.size())fail("非法批量定义名");
        auto [lo,hi]=range(left.substr(bracket+1,left.size()-bracket-2));
        List values=sequence(right);
        if(values.size()!=hi-lo+1)fail("批量定义两边的项数不一致: "+left);
        for(size_t i=lo;i<=hi;++i)out+=(assumed?"assume ":"let ")+name+"_"+
          std::to_string(i)+"="+values[i-lo]+";\n";
      }else out+=left+"="+scalar(right)+";\n";
      if(out.size()>byteLimit)fail("脚本展开超过 64 MiB");
    }
    return out;
  }
};
inline std::string expand(const std::string&source){return Expander().expand(source);}
}// namespace compact_notation
