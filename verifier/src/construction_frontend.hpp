#pragma once
/*
通用构造记号前端。

它不是第三套数学语言，只把论文省略的书写恢复为 covering.hpp 已使用的两类信息：
  1. q(...) / q↑(...) 给出的分支结构；
  2. 每个出口所使用的模深度向量。

例如 4↑ 是“固定一个二进递归前缀后接 2↑”，27↑·1 是 27↑ 的一个输入。
裸素数幂 q^e 使用 q↑ 的第 e 个标准出口 (q-1)^(e-1)0；因此
2,4,8,16,... 两两不交，q^e↑ 则从递归尾 (q-1)^(e-1) 继续。
这里先保留其余分支位置尚未指定的论文 AST；固定视图只给它选一个
标准分支，作为严格重放的候选。`.cproof` 只证宏洞数接口，不能代替
逐个 x 的代表元指派。当前还没有输出全局整数代表元表。这样转录文件
可以贴近原文，而符号内核仍只有一套。
*/
#include<bits/stdc++.h>
#include"covering.hpp"
#include"recursive_script.hpp"
#include"prefix_mdd.hpp"
#include"regular_lattice.hpp"

namespace construction_frontend{

enum class Kind{Empty,Covered,Unit,Atom,Split,Arrow,Sum,Product};
struct Term;using Ptr=std::shared_ptr<Term>;

struct Term{
  Kind kind=Kind::Empty;
  i8 value=0,prime=0,power=0;
  bool fixed_placement=0,bound_reference=0,exact_copy=0;
  //派生器会复制并改写节点；prototype 保留“从哪个原节点复制而来”。
  //它只用于给重复结构播种代表元，不参与结构相等，也不构成强制绑定。
  const Term*prototype=nullptr;
  std::string reference;
  std::vector<Ptr>child;
};

inline Ptr make(Kind kind){auto p=std::make_shared<Term>();p->kind=kind;
  p->prototype=p.get();return p;}
inline Ptr atom(i8 n){auto p=make(Kind::Atom);p->value=n;return p;}
inline Ptr node(Kind kind,std::vector<Ptr>child){auto p=make(kind);p->child=std::move(child);return p;}
inline bool nakedCovered(const Term*u){return u->kind==Kind::Covered&&u->child.empty();}

inline Ptr copy(const Ptr&u){
  auto p=std::make_shared<Term>(*u);p->child.clear();
  for(const auto&v:u->child)p->child.push_back(copy(v));
  return p;
}

inline std::pair<i8,i8>primePower(i8 n){
  for(i8 p=2;p<=n/p;++p)if(n%p==0){
    i8 x=n,e=0;while(x%p==0)x/=p,++e;
    if(x!=1||!isPrime(p))throw std::runtime_error("[构造前端] 箭头底数不是素数幂: "+std::to_string(n));
    return {p,e};
  }
  if(isPrime(n))return {n,1};
  throw std::runtime_error("[构造前端] 箭头底数不是素数幂: "+std::to_string(n));
}

class Parser{
  std::string a;size_t pos=0;
  std::function<Ptr(const std::string&)> resolve;
  inline void skip(){while(pos<a.size()&&std::isspace((unsigned char)a[pos]))++pos;}
  inline char peek(){skip();return pos<a.size()?a[pos]:'\0';}
  inline bool match(char c){skip();if(pos<a.size()&&a[pos]==c){++pos;return 1;}return 0;}
  inline bool dot(){
    skip();
    if(pos<a.size()&&(a[pos]=='*'||a[pos]=='.')){++pos;return 1;}
    const std::string middle="·";
    if(a.compare(pos,middle.size(),middle)==0){pos+=middle.size();return 1;}
    return 0;
  }
  inline i8 number(){
    skip();if(pos==a.size()||!std::isdigit((unsigned char)a[pos]))
      throw std::runtime_error("[构造前端] 需要数字，位置 "+std::to_string(pos));
    i8 n=0;
    while(pos<a.size()&&std::isdigit((unsigned char)a[pos])){
      i8 d=a[pos++]-'0';if(n>(std::numeric_limits<i8>::max()-d)/10)
        throw std::runtime_error("[构造前端] 数字溢出");
      n=n*10+d;
    }
    return n;
  }
  inline std::vector<Ptr>arguments(){
    std::vector<Ptr>ans;if(!match('('))return ans;
    bool need=1;
    while(1){
      char c=peek();
      if(c==')'){
        if(need&&!ans.empty())ans.push_back(make(Kind::Empty));
        ++pos;break;
      }
      if(c==','){
        ans.push_back(make(Kind::Empty));++pos;need=1;continue;
      }
      ans.push_back(sum());need=0;
      if(match(',')){need=1;continue;}
      if(match(')'))break;
      throw std::runtime_error("[构造前端] 参数后需要 ',' 或 ')'，位置 "+std::to_string(pos));
    }
    return ans;
  }
  Ptr factor(){
    char c=peek();
    if(c=='('){++pos;auto p=sum();if(!match(')'))throw std::runtime_error("[构造前端] 缺少 ')'");return p;}
    if(c=='x'||c=='X'){
      ++pos;auto p=make(Kind::Covered);
      if(match('{')){
        p->exact_copy=match('=');
        if(!match('$'))throw std::runtime_error("[构造前端] x{...} 需要具名引用 $NAME");
        skip();size_t begin=pos;
        if(pos==a.size()||!recursive_script::nameStart((unsigned char)a[pos]))
          throw std::runtime_error("[构造前端] x{$ 后需要结构名");
        ++pos;while(pos<a.size()&&recursive_script::nameChar((unsigned char)a[pos]))++pos;
        p->reference=a.substr(begin,pos-begin);
        if(!match('}'))throw std::runtime_error("[构造前端] x{$NAME} 缺少 '}'");
        if(!resolve)throw std::runtime_error("[构造前端] 当前上下文不支持 x 的具名引用");
        p->child.push_back(resolve(p->reference));
      }
      return p;
    }
    if(c=='$'){
      ++pos;skip();size_t begin=pos;
      if(pos==a.size()||!recursive_script::nameStart((unsigned char)a[pos]))
        throw std::runtime_error("[构造前端] $ 后需要结构名");
      ++pos;while(pos<a.size()&&recursive_script::nameChar((unsigned char)a[pos]))++pos;
      if(!resolve)throw std::runtime_error("[构造前端] 当前上下文不支持 $ 引用");
      return resolve(a.substr(begin,pos-begin));
    }
    i8 n=number();
    if(n==0)return make(Kind::Empty);
    if(n==1)return make(Kind::Unit);
    if(match('_')){
      if(!isPrime(n))throw std::runtime_error("[构造前端] 路径必须使用素数叉数");
      if(!match('{'))throw std::runtime_error("[构造前端] '_' 后需要 '{路径}'");
      std::vector<i8>word;skip();
      if(n<=10){while(pos<a.size()&&a[pos]!='}'){
          if(a[pos]==','){++pos;continue;}
          if(!std::isdigit((unsigned char)a[pos]))
            throw std::runtime_error("[构造前端] 路径中需要数码");
          i8 d=a[pos++]-'0';if(d>=n)throw std::runtime_error("[构造前端] 路径数码越界");
          word.push_back(d);skip();}
      }else while(peek()!='}'){
        i8 d=number();if(d>=n)throw std::runtime_error("[构造前端] 路径数码越界");
        word.push_back(d);if(peek()!=','&&peek()!='}')
          throw std::runtime_error("[构造前端] 大叉数路径需要逗号");
        match(',');
      }
      if(!match('}')||word.empty())throw std::runtime_error("[构造前端] 路径不能为空");
      Ptr answer=make(Kind::Unit);for(size_t i=word.size();i-->0;){
        std::vector<Ptr>child(n,make(Kind::Empty));child[word[i]]=answer;
        answer=node(Kind::Split,std::move(child));answer->prime=n;answer->power=1;
        answer->fixed_placement=1;}
      return answer;
    }
    bool arrow=match('^');
    if(arrow){
      auto [q,e]=primePower(n);auto p=node(Kind::Arrow,arguments());p->value=n;p->prime=q;p->power=e;
      if(p->child.size()>q-1)throw std::runtime_error("[构造前端] "+std::to_string(n)+"↑ 输入超过 "+std::to_string(q-1)+" 个");
      if(p->child.empty()&&q==2)p->child.push_back(make(Kind::Unit));
      return p;
    }
    if(peek()=='('){
      if(!isPrime(n))throw std::runtime_error("[构造前端] 普通分叉必须使用素数: "+std::to_string(n));
      auto p=node(Kind::Split,arguments());p->prime=n;p->power=1;
      if(p->child.size()!=n)throw std::runtime_error("[构造前端] "+std::to_string(n)+"(...) 需要 "+std::to_string(n)+" 个输入");
      return p;
    }
    return atom(n);
  }
  Ptr product(){
    auto left=factor();
    //与原记号一致：2_{11111}2↑ 中的相邻因子表示路径拼接。
    while(dot()||peek()=='('||peek()=='$'||peek()=='x'||peek()=='X'||
        std::isdigit((unsigned char)peek())){
      auto right=factor();
      //q^m↑·A 是论文对“只填写箭头的一个输入”的简写，不是两套箭头相乘。
      if(left->kind==Kind::Arrow&&left->child.empty())left->child.push_back(right);
      else {
        //p_w A 直接把 A 接到明确路径的末端。保留路径树，避免先构造
        //独立的循环格再做通用 graft，后者可能使同一子式产生庞大余因子。
        std::vector<std::pair<Ptr,size_t>>path;auto tail=left;
        while(tail->kind==Kind::Split&&tail->fixed_placement){
          size_t count=0,at=0;
          for(size_t i=0;i<tail->child.size();++i)if(tail->child[i]->kind!=Kind::Empty)++count,at=i;
          if(count!=1)break;
          path.push_back({tail,at});tail=tail->child[at];
        }
        if(!path.empty()&&tail->kind==Kind::Unit){
          for(size_t i=path.size();i-->0;){auto p=std::make_shared<Term>(*path[i].first);
            p->child[path[i].second]=right;right=std::move(p);}
          left=std::move(right);
        }else left=node(Kind::Product,{left,right});
      }
    }
    return left;
  }
  Ptr sum(){
    std::vector<Ptr>part{product()};
    while(match('+'))part.push_back(product());
    return part.size()==1?part[0]:node(Kind::Sum,std::move(part));
  }
public:
  explicit Parser(std::string source,
    std::function<Ptr(const std::string&)> resolver={}):
    a(std::move(source)),resolve(std::move(resolver)){
    auto replace=[&](const std::string&x,const std::string&y){
      for(size_t p=0;(p=a.find(x,p))!=std::string::npos;p+=y.size())a.replace(p,x.size(),y);
    };
    replace("\\uparrow","^");replace("↑","^");
  }
  inline Ptr parse(){auto p=sum();if(peek())throw std::runtime_error("[构造前端] 多余后缀，位置 "+std::to_string(pos));return p;}
};

inline std::string show(const Ptr&u){
  if(u->kind==Kind::Empty)return "0";
  if(u->kind==Kind::Covered){
    if(!u->reference.empty())return std::string(u->exact_copy?"x{=$":"x{$")+
      u->reference+"}";
    return u->child.empty()?"x":"x{"+show(u->child.front())+"}";
  }
  if(u->kind==Kind::Unit)return "1";
  if(u->kind==Kind::Atom)return std::to_string(u->value);
  if(u->kind==Kind::Sum||u->kind==Kind::Product){
    std::string ans="(";const char*op=u->kind==Kind::Sum?"+":"·";
    for(size_t i=0;i<u->child.size();++i){if(i)ans+=op;ans+=show(u->child[i]);}
    return ans+")";
  }
  std::string ans=std::to_string(u->value?u->value:u->prime);
  if(u->kind==Kind::Arrow)ans+="↑";
  ans+='(';
  for(size_t i=0;i<u->child.size();++i){if(i)ans+=',';ans+=show(u->child[i]);}
  return ans+")";
}

inline std::optional<i8>twoExponent(const Ptr&u){
  if(u->kind==Kind::Unit)return 0;
  if(u->kind!=Kind::Atom)return std::nullopt;
  i8 n=u->value,e=0;while(n>1&&n%2==0)n/=2,++e;
  return n==1?std::optional<i8>(e):std::nullopt;
}

inline Ptr dropTwoBelow(const Ptr&u,i8 depth){
  //把末尾低于当前二进上下文的 2^e 写成 x；这是对出口而不是字符串的重写。
  //x{A} 的 A 是“为何已经覆盖”的证明注解，并不是这一份待改写的新贡献；
  //若继续递归，会把 x{1} 错写成 x{x}，还会凭空制造大量裸 x。
  if(u->kind==Kind::Covered)return u;
  //8↑、16↑ 等是整段二进尾，不能因其内部补了一个 Unit 就把整段删掉。
  //在这里出现的二进尾最低模深度已经不低于删除阈值。
  if(u->kind==Kind::Arrow&&u->prime==2&&u->power>=depth&&
      u->child.size()==1&&u->child[0]->kind==Kind::Unit)return u;
  //这里的 x 不是尚待求解的洞，而是“此出口已在此前覆盖”的带类型证明。
  //保留原出口作子形状，绝对校验便能检查它确实落在此前并集中。
  auto e=twoExponent(u);if(e&&*e<depth)return node(Kind::Covered,{u});
  auto p=std::make_shared<Term>(*u);p->child.clear();
  for(const auto&v:u->child)p->child.push_back(dropTwoBelow(v,depth));
  return p;
}

inline Ptr shiftTwo(const Ptr&u,i8 depth){
  //换到另一个模 2^depth 分支以后，2^depth、2^(depth+1)↑ 相对化为 1、2。
  //具名 x 的子树同样是证明注解，不随贡献表达式作变量替换。
  if(u->kind==Kind::Covered)return u;
  i8 base=1;for(i8 i=0;i<depth;++i)base*=2;
  if(u->kind==Kind::Atom&&u->value==base)return make(Kind::Unit);
  if(u->kind==Kind::Arrow&&u->value==base*2&&u->child.size()==1&&
      u->child[0]->kind==Kind::Unit)return atom(2);
  auto p=std::make_shared<Term>(*u);p->child.clear();
  for(const auto&v:u->child)p->child.push_back(shiftTwo(v,depth));
  return p;
}

inline Ptr dropTwo01(const Ptr&u){return dropTwoBelow(u,2);}
inline Ptr shiftTwo2(const Ptr&u){return shiftTwo(u,2);}

inline Ptr within(const Ptr&u,const Ptr&ambient,const std::string&reference={}){
  //论文常先声明“以下只看 H 这个环境”，再在图里把已覆盖的
  //位置简写成 x。within(A,H) 把这句宏观前提编译进 AST：A 中的
  //每个裸 x 都变成 x{H}。已经有证明类型的 x{$B} 不能被外层环境
  //覆盖，否则会丢掉更精确的前序覆盖声明。
  if(u->kind==Kind::Covered){
    if(!u->child.empty())return u;
    auto p=std::make_shared<Term>(*u);p->child={ambient};p->reference=reference;
    //within 的环境是一次宏观限制中共用的同一个圆柱；普通
    //x{$A} 只声明形状，不强制不同出现使用同一代表元。
    p->bound_reference=1;
    return p;
  }
  auto p=std::make_shared<Term>(*u);p->child.clear();
  for(const auto&v:u->child)p->child.push_back(within(v,ambient,reference));
  return p;
}

/*
论文脚本仍使用 let/cover；右侧除普通表达式外允许无损派生器：
  drop01($A)  删除所有以 1 或 2 结尾的出口；
  shift2($A) 把 4、8↑ 相对化成 1、2。
  within($A,$H) 把 A 中的裸 x 标成“只承诺覆盖环境 H”。
它们只用于原文明确说“same inputs except ...”的地方，并直接作用于 AST。
*/
class Document{
  recursive_script::Script script;
  std::map<std::string,Ptr>done;std::set<std::string>active;
  struct TermKey{
    Kind kind=Kind::Empty;i8 value=0,prime=0,power=0;
    bool fixed_placement=0,bound_reference=0,exact_copy=0;
    std::string reference;
    std::vector<const Term*>child;
    bool operator<(const TermKey&b)const{
      return std::tie(kind,value,prime,power,fixed_placement,bound_reference,exact_copy,
        reference,child)<std::tie(b.kind,b.value,b.prime,b.power,b.fixed_placement,
        b.bound_reference,b.exact_copy,b.reference,b.child);
    }
  };
  std::map<TermKey,Ptr>unique;
  std::unordered_map<const Term*,Ptr>canonical;
  std::vector<Ptr>source_keep;

  //同一文档中结构完全相同的模式只保存一份；不同名字仍可指向同一 DAG 节点。
  //这既是常用子结构缓存，也是代表元选择必须跨 c/$ 引用传播的身份基础。
  Ptr intern(const Ptr&u){
    if(auto old=canonical.find(u.get());old!=canonical.end())return old->second;
    //保留原节点的 shared_ptr，避免地址被分配器复用后撞到 raw-pointer 缓存。
    source_keep.push_back(u);
    auto p=std::make_shared<Term>(*u);p->child.clear();TermKey key;
    key.kind=u->kind;key.value=u->value;key.prime=u->prime;key.power=u->power;
    key.fixed_placement=u->fixed_placement;
    key.bound_reference=u->bound_reference;
    key.exact_copy=u->exact_copy;
    key.reference=u->reference;
    for(const auto&v:u->child){auto child=intern(v);key.child.push_back(child.get());
      p->child.push_back(std::move(child));}
    Ptr answer;if(auto old=unique.find(key);old!=unique.end())answer=old->second;
    else answer=p,unique.emplace(std::move(key),answer);
    canonical.emplace(u.get(),answer);
    return answer;
  }

  static inline std::string trim(std::string s){return recursive_script::trim(std::move(s));}
  static inline bool call(const std::string&text,const std::string&name,std::string&inside){
    std::string s=trim(text),head=name+"(";
    if(s.rfind(head,0)!=0||s.back()!=')')return 0;
    int depth=0;
    for(size_t i=head.size();i+1<s.size();++i){
      if(s[i]=='(')++depth;else if(s[i]==')'&&--depth<0)return 0;
    }
    inside=s.substr(head.size(),s.size()-head.size()-1);return 1;
  }
  static inline std::vector<std::string>callArguments(const std::string&inside){
    std::vector<std::string>answer;size_t begin=0;int round=0,brace=0;
    for(size_t i=0;i<=inside.size();++i){char c=i<inside.size()?inside[i]:',';
      if(c=='(')++round;else if(c==')')--round;
      else if(c=='{')++brace;else if(c=='}')--brace;
      if(c==','&&!round&&!brace){answer.push_back(trim(inside.substr(begin,i-begin)));
        begin=i+1;}
      if(round<0||brace<0)throw std::runtime_error("[构造前端] 派生器括号不匹配");
    }
    if(round||brace)throw std::runtime_error("[构造前端] 派生器括号不匹配");
    return answer;
  }
  static inline std::string referenceName(const std::string&text){
    std::string s=trim(text);if(s.size()<2||s.front()!='$')return {};
    if(!recursive_script::nameStart((unsigned char)s[1]))return {};
    for(size_t i=2;i<s.size();++i)
      if(!recursive_script::nameChar((unsigned char)s[i]))return {};
    return s.substr(1);
  }
  Ptr resolveName(const std::string&name){
    if(auto i=done.find(name);i!=done.end())return i->second;
    auto i=script.definition.find(name);
    if(i==script.definition.end())throw std::runtime_error("[构造前端] 未定义结构: $"+name);
    if(!active.insert(name).second)throw std::runtime_error("[构造前端] 结构定义有环: $"+name);
    Ptr value=intern(resolveText(i->second));active.erase(name);return done[name]=value;
  }
  Ptr resolveText(const std::string&text){
    std::string inside;
    if(call(text,"drop01",inside))return dropTwo01(resolveText(inside));
    if(call(text,"shift2",inside))return shiftTwo2(resolveText(inside));
    if(call(text,"drop2_3",inside))return dropTwoBelow(resolveText(inside),3);
    if(call(text,"shift2_3",inside))return shiftTwo(resolveText(inside),3);
    if(call(text,"within",inside)){
      auto argument=callArguments(inside);
      if(argument.size()!=2||argument[0].empty()||argument[1].empty())
        throw std::runtime_error("[构造前端] within 需要结构 A 与环境 H 两个参数");
      return within(resolveText(argument[0]),resolveText(argument[1]),
        referenceName(argument[1]));
    }
    Parser parser(text,[this](const std::string&name){return resolveName(name);});
    return parser.parse();
  }
public:
  explicit Document(const std::string&source):script(recursive_script::read(source,0)){}
  inline Ptr parse(){return intern(resolveText(script.cover));}
  //合成器与报告器只读地取得已命名的 DAG 节点；仍由同一解析器负责语义。
  inline Ptr named(const std::string&name){return resolveName(name);}
  inline size_t definitions()const{return script.definition.size();}
  inline std::vector<std::string>coverLabels()const{
    std::vector<std::string>part;size_t begin=0;int depth=0;
    for(size_t i=0;i<=script.cover.size();++i){char c=i<script.cover.size()?script.cover[i]:'+';
      if(c=='(')++depth;else if(c==')')--depth;
      if(c=='+'&&!depth){std::string item=trim(script.cover.substr(begin,i-begin));begin=i+1;
        bool changed=true;while(changed&&item.size()>=2&&item.front()=='('&&item.back()==')'){
          changed=false;int d=0;bool outer=true;for(size_t k=0;k<item.size();++k){
            if(item[k]=='(')++d;else if(item[k]==')')--d;
            if(!d&&k+1<item.size()){outer=false;break;}}
          if(outer)item=trim(item.substr(1,item.size()-2)),changed=true;
        }
        if(item.size()>1&&item.front()=='$'&&
          std::all_of(item.begin()+1,item.end(),[](unsigned char x){return recursive_script::nameChar(x);}))
          part.push_back(item.substr(1));
        else part.push_back(item);
      }
    }
    return part;
  }
};

struct ContextRow{
  std::string label;
  size_t definitions=0,direct_x_sites=0,reachable_x_sites=0,typed_x_sites=0;
  std::vector<std::pair<std::string,size_t>>source;
};

struct ContextAudit{
  size_t definitions=0,reachable_definitions=0,x_definitions=0,x_sites=0,typed_x_sites=0;
  std::vector<ContextRow>row;
};

/*
`x` 的几何意义依赖所在 hole，但转录时首先需要知道缺口究竟有多大。
这里按源文件中的书写位置计数，不展开 `$`，所以一个反复复用的模式只算一次；
每个顶层块另给出其依赖闭包中需要补类型的定义。它是录入清单，不是假装
`x=1` 的覆盖证明。
*/
inline ContextAudit auditContexts(const std::string&source){
  auto script=recursive_script::read(source,0);ContextAudit answer;
  answer.definitions=script.definition.size();
  auto references=[](const std::string&text){std::vector<std::string>out;
    for(size_t i=0;i<text.size();++i)if(text[i]=='$'){
      size_t j=i+1;if(j==text.size()||
        !recursive_script::nameStart((unsigned char)text[j]))continue;
      ++j;while(j<text.size()&&recursive_script::nameChar((unsigned char)text[j]))++j;
      out.push_back(text.substr(i+1,j-i-1));i=j-1;
    }
    return out;
  };
  auto countX=[](const std::string&text){size_t n=0;
    for(size_t i=0;i<text.size();++i)if(text[i]=='x'||text[i]=='X'){
      bool left=i&&recursive_script::nameChar((unsigned char)text[i-1]);
      bool right=i+1<text.size()&&recursive_script::nameChar((unsigned char)text[i+1]);
      if(!left&&!right)++n;
    }
    return n;
  };
  auto countTypedX=[](const std::string&text){size_t n=0;
    for(size_t i=0;i<text.size();++i)if(text[i]=='x'||text[i]=='X'){
      bool left=i&&recursive_script::nameChar((unsigned char)text[i-1]);
      bool right=i+1<text.size()&&recursive_script::nameChar((unsigned char)text[i+1]);
      if(left||right)continue;
      size_t j=i+1;
      while(j<text.size()&&std::isspace((unsigned char)text[j]))++j;
      if(j<text.size()&&text[j]=='{')++n;
    }
    return n;
  };
  std::map<std::string,size_t>x_count,typed_count;
  for(const auto&[name,text]:script.definition)
    x_count[name]=countX(text),typed_count[name]=countTypedX(text);
  std::vector<std::string>item;size_t begin=0;int depth=0;
  for(size_t i=0;i<=script.cover.size();++i){char c=i<script.cover.size()?script.cover[i]:'+';
    if(c=='(')++depth;else if(c==')')--depth;
    if(c=='+'&&!depth){item.push_back(recursive_script::trim(script.cover.substr(begin,i-begin)));
      begin=i+1;}
  }
  std::set<std::string>all;
  for(size_t index=0;index<item.size();++index){ContextRow row;
    auto root=references(item[index]);row.direct_x_sites=countX(item[index]);
    if(root.size()==1&&item[index]=="$"+root[0])row.label=root[0];
    else row.label="#"+std::to_string(index+1);
    std::set<std::string>seen;std::vector<std::string>stack=root;
    while(!stack.empty()){auto name=stack.back();stack.pop_back();
      if(!seen.insert(name).second)continue;
      auto found=script.definition.find(name);
      if(found==script.definition.end())throw std::runtime_error(
        "[上下文审计] 未定义结构: $"+name);
      auto next=references(found->second);stack.insert(stack.end(),next.begin(),next.end());
    }
    row.definitions=seen.size();
    for(const auto&name:seen){all.insert(name);size_t n=x_count[name];
      row.reachable_x_sites+=n;row.typed_x_sites+=typed_count[name];
      if(n)row.source.push_back({name,n});}
    std::sort(row.source.begin(),row.source.end(),[](const auto&a,const auto&b){
      return a.second!=b.second?a.second>b.second:a.first<b.first;});
    answer.row.push_back(std::move(row));
  }
  answer.reachable_definitions=all.size();
  for(const auto&name:all){if(auto n=x_count[name])++answer.x_definitions,answer.x_sites+=n;
    answer.typed_x_sites+=typed_count[name];}
  return answer;
}

inline DV factors(i8 n){
  DV ans;
  for(i8 p=2;p<=n/p;++p)while(n%p==0)n/=p,++ans[std::to_string(p)];
  if(n>1)++ans[std::to_string(n)];
  return ans;
}

inline void add(DV&to,const DV&from){for(const auto&[p,e]:from)to[p]+=e;}
inline void add(std::map<Axis,int>&to,const std::map<Axis,int>&from){for(const auto&[p,e]:from)to[p]+=e;}

inline size_t coneCount(const Ptr&u,std::unordered_map<const Term*,size_t>&memo){
  if(auto old=memo.find(u.get());old!=memo.end())return old->second;
  size_t answer=0;
  if(u->kind==Kind::Unit||u->kind==Kind::Atom)answer=1;
  else if(u->kind==Kind::Sum||u->kind==Kind::Arrow||u->kind==Kind::Split){
    for(const auto&v:u->child){size_t n=coneCount(v,memo);
      if(answer>std::numeric_limits<size_t>::max()-n)
        throw std::runtime_error("[构造前端] 深度族数量溢出");
      answer+=n;
    }
  }else if(u->kind==Kind::Product){
    answer=1;for(const auto&v:u->child){size_t n=coneCount(v,memo);
      if(n&&answer>std::numeric_limits<size_t>::max()/n)
        throw std::runtime_error("[构造前端] 深度族数量溢出");
      answer*=n;
    }
  }
  return memo[u.get()]=answer;
}

inline std::vector<Cone>cones(const Ptr&root){
  /*
  以前 Product 会先为每个子式生成整个 vector，再重复构造
  中间笛卡尔积。大型主式有百万叶时，这些临时 vector
  比解析本身贵得多。下面把待处理因子当成一个栈，每到
  一个最终退出才写入 answer；分支顺序与旧实现相同。
  */
  std::unordered_map<const Term*,size_t>memo;
  std::vector<Cone>answer;answer.reserve(coneCount(root,memo));
  using Work=std::vector<Ptr>;
  std::function<void(Work,Cone)>walk=[&](Work work,Cone now){
    while(!work.empty()){
      Ptr u=std::move(work.back());work.pop_back();
      if(u->kind==Kind::Empty||u->kind==Kind::Covered)return;
      if(u->kind==Kind::Unit)continue;
      if(u->kind==Kind::Atom){add(now.base,factors(u->value));continue;}
      if(u->kind==Kind::Product){
        for(size_t i=u->child.size();i-->0;)work.push_back(u->child[i]);
        continue;
      }
      if(u->kind==Kind::Sum){
        for(const auto&v:u->child){Work next=work;next.push_back(v);walk(std::move(next),now);}
        return;
      }
      const Axis axis=std::to_string(u->prime);
      for(size_t i=0;i<u->child.size();++i){
        Work next=work;next.push_back(u->child[i]);Cone branch=now;
        branch.base[axis]+=u->power;if(u->kind==Kind::Arrow)++branch.loop[axis];
        branch.from+=(branch.from.empty()?"":" -> ")+std::to_string(u->value?u->value:u->prime)
          +(u->kind==Kind::Arrow?"↑[":"[")+std::to_string(i)+"]";
        walk(std::move(next),std::move(branch));
      }
      return;
    }
    answer.push_back(std::move(now));
  };
  walk(Work{root},Cone{});return answer;
}

struct ConeBlock{
  std::string path;
  std::vector<Cone>cone;
};

//只按 + 和树输入切块；每个子块补回祖先的深度前缀。若大块根是 Product，
//先按 limit 流式切片。切块不改变深度族集合，只给组合验证器增加接口。
inline std::vector<ConeBlock>coneBlocks(const Ptr&root,size_t limit=50000){
  if(!limit)throw std::runtime_error("[构造前端] coneBlocks limit 必须为正");
  std::unordered_map<const Term*,size_t>memo;std::function<std::vector<ConeBlock>(const Ptr&)>walk;
  auto chunks=[&](std::vector<Cone>all,const std::string&path){std::vector<ConeBlock>answer;
    for(size_t begin=0;begin<all.size();begin+=limit){size_t end=std::min(all.size(),begin+limit);
      ConeBlock block;block.path=path;
      if(all.size()>limit)block.path+="/"+std::to_string(begin/limit+1);
      block.cone.reserve(end-begin);std::move(all.begin()+begin,all.begin()+end,
        std::back_inserter(block.cone));answer.push_back(std::move(block));}
    return answer;};
  walk=[&](const Ptr&u)->std::vector<ConeBlock>{
    size_t count=coneCount(u,memo);if(count<=limit)return {{"",cones(u)}};
    if(u->kind!=Kind::Sum&&u->kind!=Kind::Split&&u->kind!=Kind::Arrow)
      return chunks(cones(u),"");
    std::vector<ConeBlock>answer;
    for(size_t i=0;i<u->child.size();++i){auto child=walk(u->child[i]);
      for(auto&block:child){
        if(u->kind==Kind::Split||u->kind==Kind::Arrow){const Axis axis=std::to_string(u->prime);
          for(auto&c:block.cone){c.base[axis]+=u->power;if(u->kind==Kind::Arrow)++c.loop[axis];}
          block.path="/"+std::to_string(u->value?u->value:u->prime)+
            (u->kind==Kind::Arrow?"↑[":"[")+std::to_string(i)+"]"+block.path;
        }else block.path="/sum["+std::to_string(i)+"]"+block.path;
        answer.push_back(std::move(block));
      }
    }
    return answer;
  };
  return walk(root);
}

/*
百万深度族的热路径不能给每个 (cone,axis) 建 std::map 节点。PackedSupport
把所有指数按行连续保存，回环集合放进一个 64 位掩码；生成时同时检查
同一坐标是否出现两个独立回环。数学对象仍是同一批 Cone，只改变内存布局。
*/
struct PackedSupport{
  std::vector<i8>axis;
  std::map<i8,size_t>axis_id;
  std::vector<uint16_t>depth;//row-major: depth[row*axis.size()+axis]
  std::vector<uint64_t>loop;
  bool double_loop=0;
  inline size_t rows()const{return loop.size();}
  inline uint16_t at(size_t row,size_t a)const{return depth[row*axis.size()+a];}
};

inline PackedSupport packedCones(const Ptr&root){
  PackedSupport answer;std::set<i8>axis;std::set<const Term*>seen;
  std::function<void(const Ptr&)>gather=[&](const Ptr&u){if(!seen.insert(u.get()).second)return;
    if(u->kind==Kind::Atom){i8 n=u->value;for(i8 p=2;p<=n/p;++p)if(n%p==0){
        axis.insert(p);while(n%p==0)n/=p;}if(n>1)axis.insert(n);
    }else if(u->kind==Kind::Split||u->kind==Kind::Arrow)axis.insert(u->prime);
    for(const auto&v:u->child)gather(v);
  };
  gather(root);answer.axis.assign(axis.begin(),axis.end());
  if(answer.axis.size()>64)throw std::runtime_error("[构造前端] packed 回环坐标超过 64");
  for(size_t i=0;i<answer.axis.size();++i)answer.axis_id[answer.axis[i]]=i;
  std::unordered_map<const Term*,size_t>count_memo;size_t expected=coneCount(root,count_memo);
  answer.depth.reserve(expected*answer.axis.size());answer.loop.reserve(expected);
  std::vector<uint16_t>now(answer.axis.size());std::vector<uint8_t>loops(answer.axis.size());
  std::vector<const Term*>work{root.get()};
  auto addDepth=[&](size_t a,i8 e){
    if(e>(i8)std::numeric_limits<uint16_t>::max()-now[a])
      throw std::runtime_error("[构造前端] packed 深度溢出");
    now[a]+=(uint16_t)e;
  };
  std::function<void()>walk=[&]{
    if(work.empty()){
      uint64_t mask=0;for(size_t a=0;a<loops.size();++a){if(loops[a])mask|=1ull<<a;
        if(loops[a]>1)answer.double_loop=1;}
      answer.depth.insert(answer.depth.end(),now.begin(),now.end());answer.loop.push_back(mask);return;
    }
    const Term*u=work.back();work.pop_back();
    if(u->kind==Kind::Empty||u->kind==Kind::Covered){work.push_back(u);return;}
    if(u->kind==Kind::Unit)walk();
    else if(u->kind==Kind::Atom){i8 n=u->value;std::vector<std::pair<size_t,i8>>change;
      for(i8 p=2;p<=n/p;++p)if(n%p==0){i8 e=0;while(n%p==0)n/=p,++e;
        size_t a=answer.axis_id.at(p);addDepth(a,e);change.emplace_back(a,e);}
      if(n>1){size_t a=answer.axis_id.at(n);addDepth(a,1);change.emplace_back(a,1);}
      walk();for(const auto&[a,e]:change)now[a]-=(uint16_t)e;
    }else if(u->kind==Kind::Product){size_t old=work.size();
      for(size_t i=u->child.size();i-->0;)work.push_back(u->child[i].get());
      walk();work.resize(old);
    }else if(u->kind==Kind::Sum){for(const auto&v:u->child){work.push_back(v.get());walk();work.pop_back();}
    }else{size_t a=answer.axis_id.at(u->prime);addDepth(a,u->power);
      if(u->kind==Kind::Arrow)++loops[a];
      for(const auto&v:u->child){work.push_back(v.get());walk();work.pop_back();}
      if(u->kind==Kind::Arrow)--loops[a];
      now[a]-=(uint16_t)u->power;
    }
    work.push_back(u);
  };
  walk();if(answer.rows()!=expected)throw std::runtime_error("[构造前端] packed 族数与 AST 不符");
  return answer;
}

inline i8 minimumPacked(const Ptr&root){
  std::unordered_map<const Term*,i8>memo;std::function<i8(const Ptr&)>go=[&](const Ptr&u)->i8{
    if(auto old=memo.find(u.get());old!=memo.end())return old->second;
    constexpr i8 inf=std::numeric_limits<i8>::max();i8 answer=inf;
    auto mul=[](i8 a,i8 b){
      if(a==std::numeric_limits<i8>::max()||b==std::numeric_limits<i8>::max()
        ||(b&&a>std::numeric_limits<i8>::max()/b))return std::numeric_limits<i8>::max();
      return a*b;
    };
    if(u->kind==Kind::Unit)answer=1;
    else if(u->kind==Kind::Atom)answer=u->value;
    else if(u->kind==Kind::Sum||u->kind==Kind::Split||u->kind==Kind::Arrow){
      for(const auto&v:u->child)answer=std::min(answer,go(v));
      if(u->kind==Kind::Split||u->kind==Kind::Arrow)
        for(i8 level=0;level<u->power;++level)answer=mul(answer,u->prime);
    }else if(u->kind==Kind::Product){answer=1;for(const auto&v:u->child)answer=mul(answer,go(v));}
    return memo[u.get()]=answer;
  };
  return go(root);
}

struct PackedBranchAudit{
  bool ok=1;size_t unique_nodes=0,families=0;std::string why;
};

//分支字串与深度的对应由 AST 构造归纳：Atom 给标准出口，Split 加一个
//固定数码，Arrow 加一个回环数码。唯一可能破坏参数单射的是同一路径在
//同一坐标叠加两个回环；packedCones 已逐族检查这一条件。
inline PackedBranchAudit auditPackedBranches(const Ptr&root,const PackedSupport&support){
  PackedBranchAudit answer;answer.families=support.rows();std::set<const Term*>seen;
  std::function<void(const Ptr&)>walk=[&](const Ptr&u){if(!answer.ok||!seen.insert(u.get()).second)return;
    ++answer.unique_nodes;
    if(u->kind==Kind::Atom&&u->value<=1)answer.ok=0,answer.why="数字原子必须大于 1";
    if(u->kind==Kind::Split&&u->child.size()!=u->prime)
      answer.ok=0,answer.why="普通分叉输入数错误";
    if(u->kind==Kind::Arrow&&u->child.size()>u->prime-1)
      answer.ok=0,answer.why="箭头输入数错误";
    if((u->kind==Kind::Split||u->kind==Kind::Arrow)&&(!u->power||u->prime<=1))
      answer.ok=0,answer.why="树坐标参数错误";
    for(const auto&v:u->child)walk(v);
  };
  walk(root);if(support.double_loop)answer.ok=0,answer.why="同一路径在同一坐标含两个回环";
  std::unordered_map<const Term*,size_t>memo;
  if(coneCount(root,memo)!=support.rows())answer.ok=0,answer.why="分支族数与 packed 输出不符";
  return answer;
}

//所有模族的倒数质量。它只是覆盖的必要条件，但对 +、笛卡尔积和
//箭头几何级数都可直接在 DAG 上算，不应为了一个密度数展开百万叶。
inline long double reciprocalMass(const Ptr&u,
  std::unordered_map<const Term*,long double>&memo){
  if(auto old=memo.find(u.get());old!=memo.end())return old->second;
  long double answer=0;
  if(u->kind==Kind::Unit)answer=1;
  else if(u->kind==Kind::Atom)answer=1.L/u->value;
  else if(u->kind==Kind::Sum)for(const auto&v:u->child)answer+=reciprocalMass(v,memo);
  else if(u->kind==Kind::Product){answer=1;
    for(const auto&v:u->child)answer*=reciprocalMass(v,memo);
  }else if(u->kind==Kind::Split||u->kind==Kind::Arrow){
    for(const auto&v:u->child)answer+=reciprocalMass(v,memo);
    for(i8 level=0;level<u->power;++level)answer/=u->prime;
    if(u->kind==Kind::Arrow)answer*=u->prime/(long double)(u->prime-1);
  }
  return memo[u.get()]=answer;
}

inline long double reciprocalMass(const Ptr&root){
  std::unordered_map<const Term*,long double>memo;return reciprocalMass(root,memo);
}

/*
Cone 只记模数向量，不能区分“同一 box 被两条恒等变形路径再次得到”和
“同一模数上的两个不同剩余类”。下面的 BranchCone 同时保存每个素数树上的
分支语言：fixed 是一层确定分支，repeat 是箭头递归分支的任意次重复。

这是模数互异检查与分配格规范化之间缺失的桥。完全相同的 BranchCone 可以
先按集合幂等律 A+A=A 合并；只有地址不同而模数族相交时才是真冲突。
*/
struct BranchToken{
  bool repeat=0;i8 digit=0,minimum=0;
  bool operator==(const BranchToken&)const=default;
  auto operator<=>(const BranchToken&)const=default;
};

//论文中同一棵 q 叉树上的 q,q^2,q^3,... 指 q↑ 逐层退出的标准洞：
//0,(q-1)0,(q-1)(q-1)0,...。它们必须互不相交，不能都放在 00...0。
inline std::vector<BranchToken> standardExitWord(i8 q,i8 e){
  std::vector<BranchToken>word;
  if(e)word.insert(word.end(),e-1,BranchToken{0,q-1,0}),word.push_back({0,0,0});
  return word;
}

struct BranchCone{
  Cone depth;
  std::map<Axis,std::vector<BranchToken>>branch;
};

inline void prepend(std::vector<BranchToken>&to,std::vector<BranchToken>head){
  head.insert(head.end(),to.begin(),to.end());to=std::move(head);
}

inline std::vector<BranchCone>branchCones(const Ptr&u){
  if(u->kind==Kind::Empty||u->kind==Kind::Covered)return {};
  if(u->kind==Kind::Unit)return {BranchCone{}};
  if(u->kind==Kind::Atom){
    BranchCone c;c.depth.base=factors(u->value);
    for(const auto&[axis,e]:c.depth.base){auto word=standardExitWord(std::stoull(axis),e);
      c.branch[axis].insert(c.branch[axis].end(),word.begin(),word.end());}
    return {std::move(c)};
  }
  if(u->kind==Kind::Sum){
    std::vector<BranchCone>ans;
    for(const auto&v:u->child){auto x=branchCones(v);ans.insert(ans.end(),
      std::make_move_iterator(x.begin()),std::make_move_iterator(x.end()));}
    return ans;
  }
  if(u->kind==Kind::Product){
    std::vector<BranchCone>ans{BranchCone{}};
    for(const auto&v:u->child){
      auto x=branchCones(v);std::vector<BranchCone>next;
      for(const auto&a:ans)for(const auto&b:x){
        BranchCone c=a;add(c.depth.base,b.depth.base);add(c.depth.loop,b.depth.loop);
        for(const auto&[axis,word]:b.branch)c.branch[axis].insert(c.branch[axis].end(),word.begin(),word.end());
        next.push_back(std::move(c));
      }
      ans=std::move(next);
    }
    return ans;
  }
  std::vector<BranchCone>ans;const Axis axis=std::to_string(u->prime);
  for(size_t i=0;i<u->child.size();++i){
    auto x=branchCones(u->child[i]);
    for(auto&c:x){
      c.depth.base[axis]+=u->power;
      std::vector<BranchToken>head;
      if(u->kind==Kind::Arrow){
        ++c.depth.loop[axis];head.push_back({1,u->prime-1,u->power-1});
      }
      head.push_back({0,(i8)i,0});prepend(c.branch[axis],std::move(head));
      c.depth.from+=(c.depth.from.empty()?"":" -> ")+std::to_string(u->value?u->value:u->prime)
        +(u->kind==Kind::Arrow?"↑[":"[")+std::to_string(i)+"]";
      ans.push_back(std::move(c));
    }
  }
  return ans;
}

struct BranchAudit{
  bool ok=1;size_t families=0,max_tokens=0;uint64_t digest=1469598103934665603ull;
  std::string why;
};

/*
流式重放每个 Cone 的具体分支语言。fixed 记一个数码，repeat 记
箭头回边数码的任意次重复。这里不保存百万个 BranchCone，只检查每个
叶子的字串长度与深度锥完全一致，并累积一个可重放的顺序摘要。
*/
inline BranchAudit auditBranches(const Ptr&root){
  using Work=std::vector<Ptr>;BranchAudit answer;
  auto mix=[&](uint64_t value){answer.digest^=value;answer.digest*=1099511628211ull;};
  std::function<void(Work,BranchCone)>walk=[&](Work work,BranchCone now){
    if(!answer.ok)return;
    while(!work.empty()){
      Ptr u=std::move(work.back());work.pop_back();
      if(u->kind==Kind::Empty||u->kind==Kind::Covered)return;
      if(u->kind==Kind::Unit)continue;
      if(u->kind==Kind::Atom){auto factor=factors(u->value);add(now.depth.base,factor);
        for(const auto&[axis,e]:factor){auto word=standardExitWord(std::stoull(axis),e);
          now.branch[axis].insert(now.branch[axis].end(),word.begin(),word.end());}
        continue;
      }
      if(u->kind==Kind::Product){for(size_t i=u->child.size();i-->0;)work.push_back(u->child[i]);
        continue;}
      if(u->kind==Kind::Sum){for(const auto&v:u->child){auto next=work;next.push_back(v);
          walk(std::move(next),now);}return;}
      const Axis axis=std::to_string(u->prime);
      for(size_t i=0;i<u->child.size();++i){auto next=work;next.push_back(u->child[i]);
        BranchCone branch=now;branch.depth.base[axis]+=u->power;
        if(u->kind==Kind::Arrow){++branch.depth.loop[axis];
          branch.branch[axis].push_back({1,u->prime-1,u->power-1});}
        branch.branch[axis].push_back({0,(i8)i,0});walk(std::move(next),std::move(branch));
      }
      return;
    }
    ++answer.families;mix(answer.families);
    std::set<Axis>axis;for(const auto&[q,e]:now.depth.base)(void)e,axis.insert(q);
    for(const auto&[q,e]:now.depth.loop)(void)e,axis.insert(q);
    for(const auto&[q,w]:now.branch)(void)w,axis.insert(q);
    for(const auto&q:axis){unsigned long long p=0;try{p=std::stoull(q);}catch(...){
        answer.ok=0;answer.why="分支坐标不是数字叉数: "+q;return;}
      size_t base=0,loop=0;const auto&i=now.branch.find(q);
      if(i!=now.branch.end())for(const auto&t:i->second){
        if((unsigned long long)t.digit>=p){answer.ok=0;
          answer.why="分支数码越界: "+q;return;}
        if(t.repeat){++loop;base+=t.minimum;
          if((unsigned long long)t.digit+1!=p){answer.ok=0;
            answer.why="箭头回边不在末分支: "+q;return;}
        }else ++base;
        mix(std::hash<std::string>{}(q));mix((uint64_t)t.repeat<<32|
          (uint64_t)(uint8_t)t.digit<<16|(uint16_t)t.minimum);
      }
      if(base!=(size_t)::get(now.depth.base,q)||loop!=(size_t)::get(now.depth.loop,q)||loop>1){
        answer.ok=0;answer.why="分支字串/深度锥不一致: "+q;return;}
      answer.max_tokens=std::max(answer.max_tokens,i==now.branch.end()?0:i->second.size());
    }
  };
  walk(Work{root},BranchCone{});return answer;
}

inline bool sameBranchCone(const BranchCone&a,const BranchCone&b){
  return a.depth.base==b.depth.base&&a.depth.loop==b.depth.loop&&a.branch==b.branch;
}

inline std::vector<BranchCone>idempotent(std::vector<BranchCone>box){
  std::sort(box.begin(),box.end(),[](const BranchCone&a,const BranchCone&b){
    if(a.depth.base!=b.depth.base)return a.depth.base<b.depth.base;
    if(a.depth.loop!=b.depth.loop)return a.depth.loop<b.depth.loop;
    return a.branch<b.branch;
  });
  box.erase(std::unique(box.begin(),box.end(),sameBranchCone),box.end());return box;
}

struct BranchDistinct{
  bool ok=1;size_t before=0,after=0,left=0,right=0;DV witness;
};

inline BranchDistinct distinctBranches(std::vector<BranchCone>box){
  BranchDistinct ans;ans.before=box.size();box=idempotent(std::move(box));ans.after=box.size();
  for(size_t i=0;i<box.size();++i)for(size_t j=i+1;j<box.size();++j){
    DV witness;if(intersect(box[i].depth,box[j].depth,witness)){
      ans.ok=0;ans.left=i;ans.right=j;ans.witness=std::move(witness);return ans;
    }
  }
  return ans;
}

//把论文 AST 编译到原内核的分配格。Product 是把右式嫁接到左式的每个满叶；
//Sum 直接调用符号 plus，所以同一 box 会在收集模数以前先按 A+A=A 合并。
inline Node graft(const Node&shape,const Node&leaf){
  if(std::holds_alternative<I0>(shape))return I0{};
  if(std::holds_alternative<I1>(shape))return copy(leaf);
  if(auto p=std::get_if<Tp>(&shape)){
    auto answer=std::make_unique<Tree>((*p)->n,(*p)->is_rec,(*p)->pos,(*p)->axis);
    for(i8 i=0;i<(*p)->n;++i)if(!(*p)->is_rec||i!=(*p)->pos)
      (*answer)[i]=graft((**p)[i],leaf);
    return simplify(std::move(answer));
  }
  auto answer=std::make_unique<Forest>();
  for(const auto&[n,tree]:(**std::get_if<Fp>(&shape)).son){
    Node source=copy(*tree),term=graft(source,leaf);
    if(auto p=std::get_if<Tp>(&term))answer->son.emplace(n,std::move(*p));
    else if(std::holds_alternative<I1>(term))return I1{};
  }
  return simplify(std::move(answer));
}

inline Node lattice(const Ptr&u){
  if(u->kind==Kind::Empty||u->kind==Kind::Covered)return I0{};
  if(u->kind==Kind::Unit)return I1{};
  if(u->kind==Kind::Atom){
    Node answer=I1{};i8 n=u->value;
    for(i8 q=2;q<=n/q;++q)if(n%q==0){
      i8 e=0;while(n%q==0)n/=q,++e;
      auto inner=std::make_unique<Tree>(q,0,-1ull,std::to_string(q));
      (*inner)[0]=std::move(answer);answer=std::move(inner);
      for(i8 level=1;level<e;++level){
        auto outer=std::make_unique<Tree>(q,0,-1ull,std::to_string(q));
        (*outer)[q-1]=std::move(answer);answer=std::move(outer);
      }
    }
    if(n>1){auto tree=std::make_unique<Tree>(n,0,-1ull,std::to_string(n));
      (*tree)[0]=std::move(answer);answer=std::move(tree);
    }
    return answer;
  }
  if(u->kind==Kind::Sum){
    Node answer=I0{};for(const auto&v:u->child){Node term=lattice(v);answer=plus(answer,term);}
    return answer;
  }
  if(u->kind==Kind::Product){
    Node answer=I1{};for(const auto&v:u->child){Node term=lattice(v);answer=graft(answer,term);}
    return answer;
  }
  auto tree=std::make_unique<Tree>(u->prime,u->kind==Kind::Arrow,u->prime-1,
    std::to_string(u->prime));
  for(size_t i=0;i<u->child.size();++i)(*tree)[i]=lattice(u->child[i]);
  Node answer=simplify(std::move(tree));
  for(i8 level=1;level<u->power;++level){
    auto prefix=std::make_unique<Tree>(u->prime,0,-1ull,std::to_string(u->prime));
    (*prefix)[u->prime-1]=std::move(answer);answer=std::move(prefix);
  }
  return answer;
}

enum class LatticeView{
  //绝对视图：数字原子使用递归尾的标准出口。论文仍有一些“放入某个洞”
  //没有写出祖先地址；这些局部置换取得证书后才能得到最终全局代表元。
  Contribution,
  //局部新增视图：数字/1 填满当前相对洞，x 由前序覆盖负责，空输入仍为空。
  RelativeNew,
  //局部承诺视图：连同 x 所引用的前序覆盖一起看本式能覆盖到哪里。
  WithCovered,
  //绝对承诺视图：与 Contribution 使用完全相同的数码前缀和箭头回边。
  //x{$A} 解释为具名相对子形状 A，裸 x 才解释为1；两者都放回当前
  //祖先路径后逐项检查，尚未绑定的灰色子形状会由裸 x 暴露出来。
  AbsoluteWithCovered,
  //只重放已经具名的洞。裸 x 在这个视图中仍是0，因而可以在逐步录入
  //类型时独立验收已完成部分，不会被其余尚未解释的灰格扩大成1。
  AbsoluteTypedCovered
};

using LatticeMemo=std::array<std::unordered_map<const Term*,regular_lattice::Id>,5>;
//permutation[旧出口]=新出口。搜索器目前固定递归出口，只重排有限出口，
//因此找到的结果可以直接通过交换 q↑(...) 的参数写回论文记号。
using BranchPlacement=std::unordered_map<const Term*,std::vector<i8>>;

inline regular_lattice::Id latticeMemo(const Ptr&u,regular_lattice::Manager&manager,
  LatticeView view,LatticeMemo&memo,const BranchPlacement*placement=nullptr,
  const LatticeMemo*baseline=nullptr,
  const std::unordered_set<const Term*>*dirty=nullptr){
  using RL=regular_lattice::Id;
  auto&cache=memo[(size_t)view];
  if(auto found=cache.find(u.get());found!=cache.end())return found->second;
  auto save=[&](RL answer){cache.emplace(u.get(),answer);return answer;};
  //plus/sub 的局部重算：候选只改变少数代表元变量时，未经过这些变量的
  //整棵子树仍与旧式完全相同，直接复用旧格节点。dirty 必须同时包含
  //被改变量及其全部祖先；于是下面仍按原定义计算，只有复杂度发生变化。
  if(baseline&&dirty&&!dirty->contains(u.get())){
    const auto&old=(*baseline)[(size_t)view];
    if(auto found=old.find(u.get());found!=old.end())return save(found->second);
  }
  if(u->kind==Kind::Empty)return save(manager.zero());
  if(u->kind==Kind::Covered){
    if(view!=LatticeView::WithCovered&&view!=LatticeView::AbsoluteWithCovered&&
        view!=LatticeView::AbsoluteTypedCovered)
      return save(manager.zero());
    if(u->child.empty())return save(view==LatticeView::AbsoluteTypedCovered?
      manager.zero():manager.one());
    return save(latticeMemo(u->child.front(),manager,view,memo,placement,
      baseline,dirty));
  }
  if(u->kind==Kind::Unit)return save(manager.one());
  if(u->kind==Kind::Atom){
    bool absolute=view==LatticeView::Contribution||view==LatticeView::AbsoluteWithCovered||
      view==LatticeView::AbsoluteTypedCovered;
    if(!absolute)return save(manager.one());
    const std::vector<i8>*chosen=nullptr;
    if(placement)if(auto at=placement->find(u.get());at!=placement->end())chosen=&at->second;
    size_t digit_at=0;auto digit=[&](i8 fallback,i8 q){
      i8 value=chosen&&digit_at<chosen->size()?(*chosen)[digit_at]:fallback;++digit_at;
      if(value>=q)throw std::runtime_error("[构造前端] 数字原子的代表元数码越界");
      return value;};
    RL answer=manager.one();i8 n=u->value;
    for(i8 q=2;q<=n/q;++q)if(n%q==0){
      i8 e=0;while(n%q==0)n/=q,++e;
      std::vector<RL>inner(q,manager.zero());inner[digit(0,q)]=answer;
      answer=manager.tree(std::to_string(q),q,0,q-1,std::move(inner));
      for(i8 level=1;level<e;++level){
        std::vector<RL>outer(q,manager.zero());outer[digit(q-1,q)]=answer;
        answer=manager.tree(std::to_string(q),q,0,q-1,std::move(outer));
      }
    }
    if(n>1){std::vector<RL>child(n,manager.zero());child[digit(0,n)]=answer;
      answer=manager.tree(std::to_string(n),n,0,n-1,std::move(child));}
    if(chosen&&digit_at!=chosen->size())
      throw std::runtime_error("[构造前端] 数字原子的代表元数码长度错误");
    return save(answer);
  }
  if(u->kind==Kind::Sum){
    std::vector<RL>term;term.reserve(u->child.size());
    for(const auto&v:u->child)term.push_back(latticeMemo(v,manager,view,memo,
      placement,baseline,dirty));
    return save(manager.unite(std::move(term)));
  }
  if(u->kind==Kind::Product){
    RL answer=manager.one();
    for(const auto&v:u->child)answer=manager.graft(answer,latticeMemo(v,manager,
      view,memo,placement,baseline,dirty));
    return save(answer);
  }
  std::vector<RL>child(u->prime,manager.zero());
  for(size_t i=0;i<u->child.size();++i)
    child[i]=latticeMemo(u->child[i],manager,view,memo,placement,baseline,dirty);
  i8 recursive_pos=u->prime-1;
  if(placement)if(auto at=placement->find(u.get());at!=placement->end()){
    const auto&permutation=at->second;
    if(permutation.size()!=u->prime&&permutation.size()!=u->prime+u->power-1)
      throw std::runtime_error("[构造前端] 分支置换长度错误");
    std::vector<bool>used(u->prime);std::vector<RL>moved(u->prime,manager.zero());
    for(i8 old=0;old<u->prime;++old){i8 now=permutation[old];
      if(now>=u->prime||used[now])throw std::runtime_error("[构造前端] 非法分支置换");
      used[now]=true;moved[now]=child[old];}
    child=std::move(moved);recursive_pos=permutation[u->prime-1];
  }
  RL answer=manager.zero();
  bool absolute=view==LatticeView::Contribution||view==LatticeView::AbsoluteWithCovered||
    view==LatticeView::AbsoluteTypedCovered;
  if(u->kind==Kind::Arrow&&!absolute){
    //相对证明最终一定附带箭头有限化证书。因此 q↑(A,...,A) 可先按
    //分配律写成 q↑(1,...,1)·A=A；严格无限 Contribution 视图不使用此式。
    bool same=true;RL common=child[0];
    for(i8 i=1;i<u->prime-1;++i)if(child[i]!=common){same=false;break;}
    if(same)answer=common;
  }
  if(answer==manager.zero())answer=manager.tree(std::to_string(u->prime),u->prime,
    u->kind==Kind::Arrow,recursive_pos,std::move(child));
  //q^m↑ 的 q^{m-1} 前缀属于“当前洞”的绝对地址；相对视图只验证
  //箭头在该洞内的分支骨架，深度前缀仍由 Cone 资源层完整保留。
  for(i8 level=1;absolute&&level<u->power;++level){
    i8 pos=u->prime-1;if(placement)if(auto at=placement->find(u.get());
      at!=placement->end()&&at->second.size()>u->prime+level-1)
        pos=at->second[u->prime+level-1];
    std::vector<RL>prefix(u->prime,manager.zero());prefix[pos]=answer;
    answer=manager.tree(std::to_string(u->prime),u->prime,0,u->prime-1,std::move(prefix));
  }
  return save(answer);
}

inline regular_lattice::Id lattice(const Ptr&u,regular_lattice::Manager&manager,
  LatticeView view=LatticeView::Contribution){
  LatticeMemo memo;return latticeMemo(u,manager,view,memo);
}

struct ArrowPlacementResult{
  bool found=0,complete=1;size_t candidates=0,variables=0;
  regular_lattice::Id contribution=0,promised=0,unmet=1;
  long double unmet_mass=1;
  BranchPlacement placement;
  std::vector<const Term*>order;
  struct Alternative{long double unmet_mass=1;BranchPlacement placement;};
  std::vector<Alternative>alternative;
};

enum class PlacementObjective{
  //调试较强的 x=1 义务；论文的条件 x 不应使用它作为全局判据。
  CoveredHints,
  //真正的构造目标：x=0，只让新增剩余类尽量缩小绝对空缺。
  RemainingUniverse
};

inline std::vector<std::vector<i8>> atomOptions(const Term*u){
  std::vector<i8>radix,standard;i8 n=u->value;
  for(i8 q=2;q<=n/q;++q)if(n%q==0){i8 level=0;
    while(n%q==0)n/=q,radix.push_back(q),standard.push_back(level++?q-1:0);}
  if(n>1)radix.push_back(n),standard.push_back(0);
  size_t count=1;for(i8 q:radix)count*=q;
  std::vector<std::vector<i8>>answer{standard};answer.reserve(count);
  for(size_t code=0;code<count;++code){size_t x=code;std::vector<i8>digit;
    for(i8 q:radix){digit.push_back((i8)(x%q));x/=q;}
    if(digit!=standard)answer.push_back(std::move(digit));}
  return answer;
}

inline std::vector<i8> defaultPlacement(const Term*u){
  if(u->kind==Kind::Atom)return atomOptions(u).front();
  std::vector<i8>answer(u->prime);std::iota(answer.begin(),answer.end(),0);
  for(i8 level=1;level<u->power;++level)answer.push_back(u->prime-1);
  return answer;
}

class TermPointEvaluator{
  const regular_lattice::PadicPoint&point_;
  const BranchPlacement&placement_;
  bool include_covered_=false;
  bool include_naked_=true;
  const Term*matched_covered_=nullptr;
  std::array<uint16_t,128>depth_{};
  using Continue=std::function<bool()>;

  bool atomMatch(const Term*u,const Continue&next){
    auto saved=depth_;const std::vector<i8>*chosen=nullptr;
    if(auto at=placement_.find(u);at!=placement_.end())chosen=&at->second;
    size_t digit_at=0;i8 n=u->value;
    for(i8 q=2;q<=n/q;++q)if(n%q==0){size_t begin=digit_at;
      while(n%q==0){n/=q;++digit_at;}
      size_t e=digit_at-begin;
      for(size_t level=e;level-->0;){i8 expected=chosen?(*chosen)[begin+level]:
          (level? q-1:0);
        if(point_.digit(q,depth_[q]++)!=expected){depth_=saved;return false;}}
    }
    if(n>1){i8 expected=chosen?(*chosen)[digit_at]:0;++digit_at;
      if(point_.digit(n,depth_[n]++)!=expected){depth_=saved;return false;}}
    if(chosen&&digit_at!=chosen->size()){
      depth_=saved;throw std::runtime_error("[点解释器] 数字原子的代表元长度错误");}
    bool answer=next();depth_=saved;return answer;
  }

  i8 oldBranch(const Term*u,i8 observed)const{
    auto at=placement_.find(u);if(at==placement_.end())return observed;
    const auto&p=at->second;if(p.size()!=u->prime&&p.size()!=u->prime+u->power-1)
      throw std::runtime_error("[点解释器] 分支置换长度错误");
    for(i8 old=0;old<u->prime;++old)if(p[old]==observed)return old;
    throw std::runtime_error("[点解释器] 分支置换不是双射");
  }

  bool visit(const Ptr&u,const Continue&next){
    if(u->kind==Kind::Empty)return false;
    if(u->kind==Kind::Covered){
      if(!include_covered_||(!include_naked_&&nakedCovered(u.get())))return false;
      bool answer=u->child.empty()?next():visit(u->child.front(),next);
      if(answer&&!matched_covered_)matched_covered_=u.get();
      return answer;
    }
    if(u->kind==Kind::Unit)return next();
    if(u->kind==Kind::Atom)return atomMatch(u.get(),next);
    if(u->kind==Kind::Sum){auto saved=depth_;
      for(const auto&v:u->child){depth_=saved;if(visit(v,next)){depth_=saved;return true;}}
      depth_=saved;return false;
    }
    if(u->kind==Kind::Product){std::function<bool(size_t)>sequence;
      sequence=[&](size_t at){if(at==u->child.size())return next();
        return visit(u->child[at],[&]{return sequence(at+1);});};
      return sequence(0);
    }
    auto saved=depth_;i8 q=u->prime;
    auto placed=placement_.find(u.get());
    //latticeMemo 逐层向外包 q 前缀，因此点从外向内遇到的顺序是
    //power-1,...,1；默认数码都相同时这个方向错误不会显现。
    for(i8 level=u->power;level-->1;){i8 expected=q-1;
      if(placed!=placement_.end()&&placed->second.size()>q+level-1)
        expected=placed->second[q+level-1];
      if(point_.digit(q,depth_[q]++)!=expected){depth_=saved;return false;}}
    i8 old=0;
    do{
      i8 observed=point_.digit(q,depth_[q]++);old=oldBranch(u.get(),observed);
      if(depth_[q]>=512){depth_=saved;return false;}
    }while(u->kind==Kind::Arrow&&old==q-1);
    bool answer=old<u->child.size()&&visit(u->child[old],next);
    depth_=saved;return answer;
  }
public:
  TermPointEvaluator(const regular_lattice::PadicPoint&point,
    const BranchPlacement&placement,bool include_covered=false,bool include_naked=true):
    point_(point),placement_(placement),include_covered_(include_covered),
    include_naked_(include_naked){}
  bool contains(const Ptr&root){matched_covered_=nullptr;return visit(root,[]{return true;});}
  const Term*coveredWitness(const Ptr&root){include_covered_=true;matched_covered_=nullptr;
    return visit(root,[]{return true;})?matched_covered_:nullptr;}
};

struct PointPlacementResult{
  BranchPlacement placement;std::vector<const Term*>variable;
  size_t points=0,initial_covered=0,covered=0,candidates=0,rounds=0;
};

inline std::vector<const Term*>placementVariables(const Ptr&root){
  std::vector<const Term*>answer;std::set<const Term*>seen;
  std::function<void(const Ptr&)>walk=[&](const Ptr&u){if(!seen.insert(u.get()).second)return;
    for(const auto&v:u->child)walk(v);
    if(u->kind==Kind::Atom||((u->kind==Kind::Split||u->kind==Kind::Arrow)&&
        !u->fixed_placement))answer.push_back(u.get());};
  walk(root);return answer;
}

inline PointPlacementResult improvePointPlacement(const Ptr&term,
  const std::vector<regular_lattice::PadicPoint>&point,size_t rounds=3,
  size_t candidate_limit=100000,BranchPlacement initial={},
  std::function<void(size_t,size_t,size_t)>progress={}){
  PointPlacementResult answer;answer.points=point.size();
  answer.variable=placementVariables(term);BranchPlacement current=std::move(initial);
  for(const Term*u:answer.variable)if(!current.contains(u)){
    current[u]=defaultPlacement(u);}
  auto score=[&](){if(answer.candidates>=candidate_limit)return size_t{0};
    ++answer.candidates;std::atomic<size_t>covered=0,next=0;
    size_t threads=std::min(point.size(),
      std::max<size_t>(1,std::thread::hardware_concurrency()));
    std::vector<std::thread>pool;pool.reserve(threads);
    for(size_t t=0;t<threads;++t)pool.emplace_back([&]{size_t local=0;
      while(1){size_t at=next++;if(at>=point.size())break;
        local+=TermPointEvaluator(point[at],current).contains(term);}
      covered.fetch_add(local,std::memory_order_relaxed);});
    for(auto&t:pool)t.join();
    return covered.load();};
  answer.initial_covered=answer.covered=score();answer.placement=current;
  for(size_t round=0;round<rounds&&answer.candidates<candidate_limit;++round){
    bool changed=0;
    for(const Term*u:answer.variable){if(answer.candidates>=candidate_limit)break;
      auto original=current[u],best=original;size_t best_score=answer.covered;
      std::vector<std::vector<i8>>option;
      if(u->kind==Kind::Atom)option=atomOptions(u);
      else{option.push_back(original);i8 last=u->prime;
        if(u->kind==Kind::Arrow)--last;
        for(i8 i=0;i<last;++i)for(i8 j=i+1;j<last;++j){auto p=original;
          std::swap(p[i],p[j]);option.push_back(std::move(p));}}
      for(const auto&p:option){if(p==original)continue;current[u]=p;size_t value=score();
        if(value>best_score)best_score=value,best=p;}
      current[u]=best;if(best!=original)changed=1;
      answer.covered=best_score;if(best_score>answer.initial_covered)answer.placement=current;
      if(progress)progress(round,answer.candidates,answer.covered);
      if(answer.covered==point.size())break;
    }
    answer.rounds=round+1;if(!changed||answer.covered==point.size())break;
  }
  answer.placement=current;return answer;
}

inline std::pair<std::vector<std::vector<i8>>,bool> branchOptions(
  const Term*u,bool fix_recursive){
  std::vector<i8>identity(u->prime);std::iota(identity.begin(),identity.end(),0);
  std::vector<std::vector<i8>>all;std::set<std::vector<std::pair<int,uintptr_t>>>layout;
  auto append=[&](const std::vector<i8>&p){
    //0=省略的空出口，1=实际孩子，2=递归出口。尤其不能把后两类 null
    //混同，否则稀疏箭头移动回边时会被错误去重。
    std::vector<std::pair<int,uintptr_t>>actual(u->prime,{0,0});
    for(i8 old=0;old<u->prime;++old){
      if(u->kind==Kind::Arrow&&old==u->prime-1)actual[p[old]]={2,0};
      else if((size_t)old<u->child.size())
        actual[p[old]]={1,(uintptr_t)u->child[old].get()};
    }
    if(layout.insert(std::move(actual)).second)all.push_back(p);
  };
  if(u->prime<=8){auto p=identity;do append(p);while(std::next_permutation(p.begin(),
      u->kind==Kind::Arrow&&fix_recursive?p.end()-1:p.end()));
    return {std::move(all),true};}
  //大叉数不生成 q!：给局部改进器单位排列和一次换位，反复迭代仍可
  //到达任意排列；但单次穷举入口会据此如实标为不完整。
  append(identity);
  for(i8 i=0;i<u->prime;++i)for(i8 j=i+1;j<u->prime;++j){
    if(u->kind==Kind::Arrow&&fix_recursive&&(i==u->prime-1||j==u->prime-1))continue;
    auto p=identity;std::swap(p[i],p[j]);append(p);
  }
  return {std::move(all),false};
}

/*
搜索含 x 的分叉节点。普通 Split 的重复空孩子会按实际布局去重；Arrow
可选择固定或移动递归出口。候选得分只作导航，found 仍只由精确包含式决定。
fixed 可把前一阶段选出的外层位置传给下一阶段，保证选择不会局部失忆。
*/
inline ArrowPlacementResult searchBranchPlacement(const Ptr&term,
  regular_lattice::Manager&manager,regular_lattice::Id covered,
  size_t candidate_limit,bool search_arrows,bool search_splits,bool fix_recursive,
  const BranchPlacement&fixed={},size_t keep_alternatives=0){
  ArrowPlacementResult answer;BranchPlacement current=fixed;
  std::unordered_map<const Term*,bool>contains_memo;std::set<const Term*>seen;
  std::function<bool(const Ptr&)>contains=[&](const Ptr&u){
    if(auto at=contains_memo.find(u.get());at!=contains_memo.end())return at->second;
    bool yes=u->kind==Kind::Covered;
    for(const auto&v:u->child)yes=contains(v)||yes;
    return contains_memo[u.get()]=yes;};
  std::function<void(const Ptr&)>collect=[&](const Ptr&u){
    if(!seen.insert(u.get()).second)return;
    for(const auto&v:u->child)collect(v);
    if(contains(u)&&((search_arrows&&u->kind==Kind::Arrow)||
        (search_splits&&u->kind==Kind::Split)))answer.order.push_back(u.get());};
  collect(term);answer.variables=answer.order.size();

  std::vector<std::vector<std::vector<i8>>>option;option.reserve(answer.order.size());
  for(const Term*u:answer.order){
    auto [all,complete]=branchOptions(u,fix_recursive);answer.complete&=complete;
    option.push_back(std::move(all));
  }

  auto evaluate=[&](){
    ++answer.candidates;LatticeMemo memo;
    auto contribution=latticeMemo(term,manager,LatticeView::Contribution,memo,&current);
    auto promised=latticeMemo(term,manager,LatticeView::AbsoluteWithCovered,memo,&current);
    auto available=manager.plus(covered,contribution);
    auto unmet=manager.subtract(promised,available,1);
    long double mass=manager.massUpper(unmet);
    if(keep_alternatives)answer.alternative.push_back({mass,current});
    if(answer.candidates==1||mass<answer.unmet_mass){
      answer.contribution=contribution;answer.promised=promised;answer.unmet=unmet;
      answer.unmet_mass=mass;answer.placement=current;}
    if(!unmet){answer.found=1;answer.placement=current;
      answer.contribution=contribution;answer.promised=promised;answer.unmet=0;
      answer.unmet_mass=0;}
  };
  std::function<void(size_t)>visit=[&](size_t at){
    if(answer.found)return;
    if(answer.candidates>=candidate_limit){answer.complete=0;return;}
    if(at==answer.order.size()){evaluate();return;}
    const Term*u=answer.order[at];
    for(const auto&p:option[at]){current[u]=p;visit(at+1);
      if(answer.found||!answer.complete)break;}
    if(!fixed.contains(u))current.erase(u);
  };
  visit(0);
  std::stable_sort(answer.alternative.begin(),answer.alternative.end(),
    [](const auto&a,const auto&b){return a.unmet_mass<b.unmet_mass;});
  if(answer.alternative.size()>keep_alternatives)
    answer.alternative.resize(keep_alternatives);
  return answer;
}

/*
大块建议器：在全部含 x 的 Split/Arrow 上做坐标下降，并从确定性伪随机
位置重启。评分可以不单调地从新起点开始，但最终 found 仍只认精确的
promised-(covered+contribution)=0。它不属于验证器的信任边界。
*/
inline ArrowPlacementResult improveBranchPlacement(const Ptr&term,
  regular_lattice::Manager&manager,regular_lattice::Id context,
  size_t candidate_limit=200000,size_t restarts=12,size_t rounds=8,
  std::function<void(size_t,size_t)>progress={},
  PlacementObjective objective=PlacementObjective::CoveredHints){
  ArrowPlacementResult answer;answer.complete=0;
  std::unordered_map<const Term*,bool>contains_memo;std::set<const Term*>seen;
  std::function<bool(const Ptr&)>contains=[&](const Ptr&u){
    if(auto at=contains_memo.find(u.get());at!=contains_memo.end())return at->second;
    bool yes=u->kind==Kind::Covered;for(const auto&v:u->child)yes=contains(v)||yes;
    return contains_memo[u.get()]=yes;};
  std::function<void(const Ptr&)>collect=[&](const Ptr&u){
    if(!seen.insert(u.get()).second)return;
    for(const auto&v:u->child)collect(v);
    if(u->kind==Kind::Atom||
        (contains(u)&&(u->kind==Kind::Arrow||u->kind==Kind::Split)))
      answer.order.push_back(u.get());};
  collect(term);answer.variables=answer.order.size();
  std::vector<std::vector<std::vector<i8>>>option;option.reserve(answer.variables);
  //大型局部改进先固定箭头回边；移动回边需要 mutually-recursive sub 状态，
  //不能交给当前只在返回后缓存的二元差递归。
  for(const Term*u:answer.order)option.push_back(u->kind==Kind::Atom?
    atomOptions(u):branchOptions(u,true).first);
  std::mt19937_64 random(0x44c0ffeeULL);BranchPlacement current;

  struct Score{long double mass=2;regular_lattice::Id contribution=0,promised=0,unmet=1;};
  auto evaluate=[&](){
    Score score;if(answer.candidates>=candidate_limit)return score;
    ++answer.candidates;LatticeMemo memo;
    score.contribution=latticeMemo(term,manager,LatticeView::Contribution,memo,&current);
    if(objective==PlacementObjective::RemainingUniverse){
      //context 直接就是当前空缺 H；H-C 比先构造 U+C 再取补集小得多。
      score.promised=context;score.unmet=manager.subtract(context,score.contribution,1);
    }else{
      auto available=manager.plus(context,score.contribution);
      score.promised=latticeMemo(term,manager,LatticeView::AbsoluteWithCovered,memo,&current);
      score.unmet=manager.subtract(score.promised,available,1);
    }
    score.mass=manager.massUpper(score.unmet);
    if(progress&&(answer.candidates==1||answer.candidates%1000==0))
      progress(answer.candidates,manager.nodes());
    if(answer.candidates==1||score.mass<answer.unmet_mass){
      answer.contribution=score.contribution;answer.promised=score.promised;
      answer.unmet=score.unmet;answer.unmet_mass=score.mass;answer.placement=current;}
    if(!score.unmet){answer.found=1;answer.placement=current;
      answer.contribution=score.contribution;answer.promised=score.promised;
      answer.unmet=0;answer.unmet_mass=0;}
    return score;
  };

  for(size_t restart=0;restart<restarts&&!answer.found&&answer.candidates<candidate_limit;
      ++restart){
    if(!restart){current.clear();for(size_t i=0;i<answer.order.size();++i)
        current[answer.order[i]]=option[i][0];}
    else{
      //保留当前最好宏观布局，只扰动少数交互位置；完全随机化几十个变量
      //几乎总会破坏已经建立的覆盖关系。
      current=answer.placement;size_t mutations=2+restart%5;
      for(size_t k=0;k<mutations;++k){size_t i=random()%answer.order.size();
        current[answer.order[i]]=option[i][random()%option[i].size()];}
    }
    Score now=evaluate();
    for(size_t round=0;round<rounds&&!answer.found&&answer.candidates<candidate_limit;
        ++round){
      bool changed=0;
      for(size_t i=0;i<answer.order.size()&&!answer.found&&
          answer.candidates<candidate_limit;++i){
        const Term*u=answer.order[i];auto original=current[u],best_perm=original;
        long double best_mass=now.mass;Score best_score=now;
        for(const auto&p:option[i]){current[u]=p;Score candidate=evaluate();
          if(answer.found){now=candidate;break;}
          if(candidate.mass+1e-18L<best_mass){best_mass=candidate.mass;
            best_perm=p;best_score=candidate;}}
        current[u]=best_perm;if(best_perm!=original)changed=1;now=best_score;
      }
      if(!changed)break;
    }
  }
  return answer;
}

struct GlobalShiftResult{
  std::vector<std::map<std::pair<i8,size_t>,i8>>shift;
  size_t samples=0,initial_uncovered=0,uncovered=0,coordinates=0;
};

/*
模块内的同一坐标必须同步移动。建议器在整套构造上做坐标下降：采样只比较
候选顺序，选出的有限张置换表随后还要由精确 sub 从头重放。这样不会为每个
试探候选建立几十万节点的临时 DAG，也不会把独立出现位置错误地拆开。
*/
inline GlobalShiftResult improveGlobalShifts(
  const std::vector<regular_lattice::Id>&part,const regular_lattice::Manager&manager,
  size_t fixed_prefix=5,size_t sample_count=65536,size_t rounds=2,
  const std::vector<std::pair<i8,size_t>>&coordinate={
    {2,0},{2,1},{2,2},{2,3},{2,4},{2,5},
    {3,0},{3,1},{3,2},{3,3},{5,0},{5,1},{5,2},{7,0},{7,1}},
  std::function<void(size_t,size_t,i8,size_t,size_t)>progress={},
  const std::set<size_t>&fixed_block={}){
  GlobalShiftResult answer;answer.samples=sample_count;answer.shift.resize(part.size());
  if(part.empty()||!sample_count)return answer;
  regular_lattice::SampleEvaluator evaluator(manager);
  using Byte=uint8_t;std::vector<std::vector<Byte>>inside(part.size(),
    std::vector<Byte>(sample_count));
  size_t chunk=1024,chunks=(sample_count+chunk-1)/chunk;
  auto parallel=[&](size_t tasks,const std::function<void(size_t)>&work){
    std::atomic<size_t>next=0;size_t threads=std::min(tasks,
      std::max<size_t>(1,std::thread::hardware_concurrency()));
    std::vector<std::thread>pool;pool.reserve(threads);
    for(size_t t=0;t<threads;++t)pool.emplace_back([&]{while(1){size_t job=next++;
      if(job>=tasks)return;
      work(job);}});
    for(auto&t:pool)t.join();};
  auto zero=evaluator.shifts({});
  parallel(part.size()*chunks,[&](size_t task){size_t block=task/chunks,c=task%chunks;
    size_t begin=c*chunk,end=std::min(sample_count,begin+chunk);
    for(size_t sample=begin;sample<end;++sample)
      inside[block][sample]=evaluator.contains(part[block],sample,zero);
  });
  std::vector<uint16_t>cover_count(sample_count);
  for(const auto&block:inside)for(size_t sample=0;sample<sample_count;++sample)
    cover_count[sample]+=block[sample];
  auto missing=[&](){return (size_t)std::count(cover_count.begin(),cover_count.end(),0);};
  answer.initial_uncovered=answer.uncovered=missing();

  fixed_prefix=std::min(fixed_prefix,part.size());
  for(size_t round=0;round<rounds;++round){bool changed=false;
    for(size_t block=fixed_prefix;block<part.size();++block){
      if(fixed_block.contains(block))continue;
      for(auto [q,depth]:coordinate){
      std::vector<std::vector<Byte>>candidate(q,std::vector<Byte>(sample_count));
      std::vector<std::atomic<size_t>>miss(q);for(auto&x:miss)x=0;
      parallel((size_t)q*chunks,[&](size_t task){size_t s=task/chunks,c=task%chunks;
        auto shift=answer.shift[block];shift[{q,depth}]=(i8)s;
        auto digits=evaluator.shifts(shift);size_t begin=c*chunk;
        size_t end=std::min(sample_count,begin+chunk),local=0;
        for(size_t sample=begin;sample<end;++sample){Byte value=
            evaluator.contains(part[block],sample,digits);candidate[s][sample]=value;
          if((int)cover_count[sample]-(int)inside[block][sample]+value==0)++local;}
        miss[s].fetch_add(local,std::memory_order_relaxed);
      });
      i8 old=answer.shift[block][{q,depth}],best=old;size_t best_missing=miss[old].load();
      for(i8 s=0;s<q;++s)if(miss[s].load()<best_missing)
        best=s,best_missing=miss[s].load();
      if(best!=old){changed=true;for(size_t sample=0;sample<sample_count;++sample){
          cover_count[sample]=(uint16_t)((int)cover_count[sample]-inside[block][sample]+
            candidate[best][sample]);inside[block][sample]=candidate[best][sample];}
        answer.shift[block][{q,depth}]=best;answer.uncovered=best_missing;}
        ++answer.coordinates;if(progress)progress(round,block,q,depth,answer.uncovered);
      }
    }
    if(!changed)break;
  }
  answer.uncovered=missing();return answer;
}

inline void collect(const regular_lattice::Manager&manager,regular_lattice::Id id,
  Cone now,std::vector<Cone>&answer){
  using regular_lattice::Kind;const auto&u=manager[id];
  if(u.kind==Kind::Zero)return;
  if(u.kind==Kind::One){answer.push_back(std::move(now));return;}
  if(u.kind==Kind::Union){for(auto v:u.child)collect(manager,v,now,answer);return;}
  for(i8 i=0;i<u.arity;++i)if(!u.recursive||i!=u.pos){
    Cone next=now;++next.base[u.axis];if(u.recursive)++next.loop[u.axis];
    next.from+=(next.from.empty()?"":" -> ")+u.axis+(u.recursive?"↑[":"[")+
      std::to_string(i)+"]";
    collect(manager,u.child[i],std::move(next),answer);
  }
}

inline std::vector<Cone>cones(const regular_lattice::Manager&manager,
  regular_lattice::Id root){
  std::vector<Cone>answer;collect(manager,root,Cone{},answer);return answer;
}

struct RelativeAudit{
  regular_lattice::Manager manager;
  regular_lattice::Id added=0,promised=0,required=0,remainder=0;
  std::vector<Cone>required_type,hole_type;
};

inline RelativeAudit auditRelative(const Ptr&root){
  RelativeAudit answer;LatticeMemo memo;
  answer.added=latticeMemo(root,answer.manager,LatticeView::RelativeNew,memo);
  answer.promised=latticeMemo(root,answer.manager,LatticeView::WithCovered,memo);
  answer.required=answer.manager.subtract(answer.promised,answer.added,1);
  answer.remainder=answer.manager.subtract(answer.manager.one(),answer.promised,1);
  answer.required_type=cones(answer.manager,answer.required);
  answer.hole_type=cones(answer.manager,answer.remainder);
  return answer;
}

struct LatticeAudit{
  regular_lattice::Manager manager;regular_lattice::Id covered=0,remainder=1;
  bool obligations=1,sub_supported=1;size_t failed_part=0;std::string why;
};

struct ExactCoverStep{
  size_t index=0,x_occurrences=0,nodes=0;
  std::string label;
  bool obligation_checked=0;
  regular_lattice::Id contribution=0,promised=0,unmet=0,covered=0;
};

struct ExactCoverAudit{
  regular_lattice::Manager manager;
  regular_lattice::Id covered=0,remainder=1;
  bool obligations=1,full=0,sub_supported=1;
  size_t failed_part=0,x_occurrences=0;
  std::string why;
  std::vector<ExactCoverStep>step;
};

struct ExactSubStep{
  size_t index=0,nodes=0;std::string label;
  regular_lattice::Id contribution=0,remainder=1;
  long double remainder_mass_upper=1;
};

struct ExactSubAudit{
  regular_lattice::Manager manager;regular_lattice::Id remainder=1;
  bool full=0,sub_supported=1,limit_reached=0;size_t stopped_part=0;
  std::string why;std::vector<ExactSubStep>step;
};

using ExactSubProgress=std::function<void(const ExactSubStep&)>;

/*
同一批真正新增的剩余类也可以从补集一项项扣除。构造的自然顺序通常让
空缺持续变小，因此这条路径正好对应人手验证时的 sub，而不是先建立
一个巨大的全局并集。node_limit 只保护交互诊断；取 0 表示不设上限。
*/
inline ExactSubAudit auditExactSub(const Ptr&root,const std::vector<std::string>&label={},
  ExactSubProgress progress={},size_t node_limit=0){
  ExactSubAudit answer;LatticeMemo memo;
  std::vector<Ptr>part=root->kind==Kind::Sum?root->child:std::vector<Ptr>{root};
  for(size_t i=0;i<part.size();++i){
    ExactSubStep row;row.index=i+1;row.label=i<label.size()?label[i]:"#"+std::to_string(i+1);
    row.contribution=latticeMemo(part[i],answer.manager,LatticeView::Contribution,memo);
    try{answer.remainder=answer.manager.subtract(answer.remainder,row.contribution,1);}
    catch(const std::exception&e){answer.sub_supported=0;answer.stopped_part=i+1;answer.why=e.what();break;}
    row.remainder=answer.remainder;row.nodes=answer.manager.nodes();
    row.remainder_mass_upper=answer.manager.massUpper(answer.remainder);
    answer.step.push_back(row);if(progress)progress(answer.step.back());
    if(!answer.remainder)break;
    if(node_limit&&answer.manager.nodes()>node_limit){answer.limit_reached=1;
      answer.stopped_part=i+1;break;}
  }
  answer.full=!answer.remainder;return answer;
}

struct LatticeFrontier{
  size_t reachable_nodes=0;std::map<std::string,size_t>axis_nodes;
  std::vector<std::string>box;
};

/*
把未覆盖正则格压成少量人可读路径。r* i 表示沿递归分支 r 重复任意次后
从 i 退出；它描述的是一个参数化 box 族，不会为诊断而展开无限树。
*/
inline LatticeFrontier latticeFrontier(const regular_lattice::Manager&manager,
  regular_lattice::Id root,size_t limit=20,i8 max_axis=7){
  LatticeFrontier answer;std::set<regular_lattice::Id>seen;
  std::function<void(regular_lattice::Id)>count=[&](auto id){if(id<=1||!seen.insert(id).second)return;
    ++answer.reachable_nodes;const auto&u=manager[id];
    if(u.kind==regular_lattice::Kind::Tree)++answer.axis_nodes[u.axis];
    for(auto child:u.child)count(child);
  };count(root);
  std::set<std::string>emitted;size_t leaves=0;
  std::function<void(regular_lattice::Id,std::map<std::string,std::string>)>walk=
    [&](auto id,std::map<std::string,std::string>path){
      if(answer.box.size()>=limit||leaves>=10000||!id)return;
      if(id==manager.one()){
        ++leaves;std::string text;for(const auto&[axis,word]:path){i8 q=0;
          try{q=std::stoull(axis);}catch(...){continue;}if(q>max_axis)continue;
          if(!text.empty())text+=" · ";
          text+=axis+"_{"+word+"}";
        }
        if(emitted.insert(text).second)answer.box.push_back(text.empty()?"1":text);
        return;
      }
      const auto&u=manager[id];if(u.kind==regular_lattice::Kind::Union){
        for(auto child:u.child)walk(child,path);
        return;
      }
      for(i8 i=0;i<u.arity;++i)if(!u.recursive||i!=u.pos){auto next=path;
        if(!next[u.axis].empty())next[u.axis]+=',';
        if(u.recursive)next[u.axis]+="("+std::to_string(u.pos)+"*)";
        next[u.axis]+=std::to_string(i);walk(u.child[i],std::move(next));
      }
    };
  walk(root,{});return answer;
}

using ExactCoverProgress=std::function<void(const ExactCoverStep&)>;

//prior-context 的充分检查。Contribution 与 AbsoluteWithCovered 具有相同
//绝对地址；x{$A} 精确重放 A，裸 x 暂按1诊断。若论文的 x 只指环境中的
//灰色子形状，裸 x 的失败只表示尚缺类型证书。
//有限回边的补集化简由独立收尾证书授权。
inline ExactCoverAudit auditExactCover(const Ptr&root,
  const std::vector<std::string>&label={},ExactCoverProgress progress={},
  bool complete_union=0){
  ExactCoverAudit answer;LatticeMemo memo;
  std::vector<Ptr>part=root->kind==Kind::Sum?root->child:std::vector<Ptr>{root};
  auto countX=[](const Ptr&term){size_t count=0;std::function<void(const Ptr&)>walk=
    [&](const Ptr&u){if(u->kind==Kind::Covered)++count;for(const auto&v:u->child)walk(v);};
    walk(term);return count;};
  for(size_t i=0;i<part.size();++i){
    ExactCoverStep row;row.index=i+1;row.label=i<label.size()?label[i]:"#"+std::to_string(i+1);
    row.x_occurrences=countX(part[i]);answer.x_occurrences+=row.x_occurrences;
    row.contribution=latticeMemo(part[i],answer.manager,LatticeView::Contribution,memo);
    row.promised=latticeMemo(part[i],answer.manager,LatticeView::AbsoluteWithCovered,memo);
    auto available=answer.manager.plus(answer.covered,row.contribution);
    if(answer.obligations&&answer.sub_supported)try{
      row.obligation_checked=1;
      row.unmet=answer.manager.subtract(row.promised,available,1);
      if(row.unmet){answer.obligations=0;answer.failed_part=i+1;}
    }catch(const std::exception&e){
      answer.sub_supported=0;answer.failed_part=i+1;answer.why=e.what();
    }
    answer.covered=row.covered=available;row.nodes=answer.manager.nodes();
    answer.step.push_back(row);if(progress)progress(answer.step.back());
    if((!answer.obligations||!answer.sub_supported)&&!complete_union)break;
  }
  answer.full=answer.covered==answer.manager.one();
  if(!answer.full&&answer.sub_supported)try{
    answer.remainder=answer.manager.subtract(answer.manager.one(),answer.covered,1);
    answer.full=answer.remainder==answer.manager.zero();
  }catch(const std::exception&e){answer.sub_supported=0;answer.why=e.what();}
  return answer;
}

inline LatticeAudit auditLattice(const Ptr&root){
  LatticeAudit answer;LatticeMemo memo;
  std::vector<Ptr>part=root->kind==Kind::Sum?root->child:std::vector<Ptr>{root};
  for(size_t i=0;i<part.size();++i){
    auto contribution=latticeMemo(part[i],answer.manager,LatticeView::Contribution,memo);
    auto promised=latticeMemo(part[i],answer.manager,LatticeView::WithCovered,memo);
    auto available=answer.manager.plus(answer.covered,contribution);
    if(answer.obligations&&answer.sub_supported)try{
      if(answer.manager.subtract(promised,available,1)!=answer.manager.zero()){
        answer.obligations=0;answer.failed_part=i+1;
      }
    }catch(const std::exception&e){
      answer.sub_supported=0;answer.failed_part=i+1;answer.why=e.what();
    }
    answer.covered=available;
  }
  if(answer.sub_supported)try{
    answer.remainder=answer.manager.subtract(answer.manager.one(),answer.covered,1);
  }catch(const std::exception&e){answer.sub_supported=0;answer.why=e.what();}
  return answer;
}

inline bool distinct(const std::vector<Cone>&a,size_t*left=nullptr,size_t*right=nullptr,DV*witness=nullptr){
  for(size_t i=0;i<a.size();++i)for(const auto&[axis,count]:a[i].loop)if(count>1){
    if(left)*left=i;
    if(right)*right=i;
    if(witness){*witness=a[i].base;++(*witness)[axis];}
    return 0;
  }
  for(size_t i=0;i<a.size();++i)for(size_t j=i+1;j<a.size();++j){
    DV w;if(intersect(a[i],a[j],w)){
      if(left)*left=i;
      if(right)*right=j;
      if(witness)*witness=std::move(w);
      return 0;
    }
  }
  return 1;
}

struct DistinctMdd{
  bool ok=1;size_t nodes=0,cache=0,current=0;
  std::vector<Axis>axis_order;
};

using MddProgress=std::function<void(size_t done,size_t total,size_t nodes,size_t cache)>;

inline DistinctMdd distinctMdd(const std::vector<Cone>&cone,MddProgress progress={}){
  //把每个指数坐标截到“所有端点的最大值 + 溢出桶”。固定指数是单点，
  //箭头指数 [b,∞) 是 b 到溢出桶的区间；因此截断前后是否相交完全等价。
  std::map<i8,i8>high;
  for(const auto&c:cone){
    for(const auto&[axis,e]:c.base)high[std::stoull(axis)]=std::max(high[std::stoull(axis)],e);
    for(const auto&[axis,e]:c.loop)(void)e,high.try_emplace(std::stoull(axis),0);
  }
  struct Coordinate{i8 prime=0,high=0;unsigned long long compatible=0;};
  std::vector<Coordinate>coordinate;
  for(const auto&[p,e]:high)coordinate.push_back({p,e,0});

  /*
  MDD 的集合不随变量顺序改变，但 DAG 大小会相差很大。用均匀抽样
  估计“一对深度族在本坐标仍相容”的对数，越能早期区分的
  坐标越靠前。这只改变计算顺序，不改变证书语义。
  */
  const size_t samples=std::min<size_t>(cone.size(),65536);
  if(samples>1)for(auto&x:coordinate){
    const Axis axis=std::to_string(x.prime);std::vector<unsigned long long>fixed(x.high+2),loop(x.high+2);
    for(size_t k=0;k<samples;++k){
      const Cone&c=cone[k*cone.size()/samples];i8 base=get(c.base,axis);
      (get(c.loop,axis)?loop:fixed).at(base)++;
    }
    unsigned long long pairs=0,all_loop=0;
    for(auto n:loop)all_loop+=n;
    pairs+=all_loop*(all_loop-1)/2;
    unsigned long long suffix=0;
    for(size_t e=fixed.size();e-->0;){
      pairs+=fixed[e]*(fixed[e]-1)/2;suffix+=fixed[e];pairs+=loop[e]*suffix;
    }
    x.compatible=pairs;
  }
  std::stable_sort(coordinate.begin(),coordinate.end(),[](const Coordinate&a,const Coordinate&b){
    return a.compatible!=b.compatible?a.compatible<b.compatible:a.prime<b.prime;
  });

  prefix_mdd::Schema schema;size_t index=0;
  for(const auto&x:coordinate){auto p=x.prime,e=x.high;
    schema.space.by_id[std::to_string(p)]=index++;
    schema.space.axis.push_back({std::to_string(p),(i8)e+2});
  }
  schema.max_depth.assign(schema.space.axis.size(),1);schema.at.resize(schema.space.axis.size());
  for(size_t i=0;i<schema.space.axis.size();++i){
    schema.at[i]={schema.slot.size()};schema.slot.push_back({i,0,schema.space.axis[i].arity});
  }
  prefix_mdd::Manager manager(std::move(schema));
  manager.reserve(std::max<size_t>(1024,cone.size()*2),std::max<size_t>(1024,cone.size()*3));
  prefix_mdd::NodeId root=0;const size_t stride=std::max<size_t>(1,cone.size()/200);
  auto result=[&](bool ok,size_t current){
    DistinctMdd answer{ok,manager.nodes(),manager.cachedDisjointOperations(),current,{}};
    for(const auto&x:coordinate)answer.axis_order.push_back(std::to_string(x.prime));
    return answer;
  };
  if(progress)progress(0,cone.size(),manager.nodes(),manager.cachedDisjointOperations());
  for(size_t current=0;current<cone.size();++current){const auto&c=cone[current];
    for(const auto&[axis,count]:c.loop)if(count>1){
      (void)axis;return result(0,current);
    }
    prefix_mdd::NodeId term=1;const auto&s=manager.getSchema();
    for(size_t slot=s.slot.size();slot-->0;){
      const std::string&axis=s.space.axis[s.slot[slot].axis].id;i8 base=get(c.base,axis);
      bool loop=get(c.loop,axis);std::vector<prefix_mdd::NodeId>child(s.slot[slot].arity,0);
      if(loop)for(size_t e=base;e<child.size();++e)child[e]=term;
      else child.at(base)=term;
      term=manager.make(slot,std::move(child));
    }
    auto inserted=manager.insertDisjoint(root,term);
    if(!inserted.disjoint)return result(0,current);
    root=inserted.root;
    if(progress&&((current+1)%stride==0||current+1==cone.size()))
      progress(current+1,cone.size(),manager.nodes(),manager.cachedDisjointOperations());
  }
  return result(1,cone.size());
}

/*
大型论文构造天然按顶层具名式分块。若两个块在某个指数坐标上的投影
不相交，则它们的笛卡尔积锥当然不相交；这是一条很小、可重放的证书。
只有所有单坐标投影都相交的块对，才需要把两块交给联合 MDD。
*/
struct BlockPair{
  size_t left=0,right=0;Axis axis;unsigned long long candidates=0;
  std::vector<Axis>order;
};

struct BlockPairs{
  size_t total=0,separated=0;
  std::vector<BlockPair>unresolved;
};

inline BlockPairs separateBlockPairs(const std::vector<std::vector<Cone>>&block){
  struct Projection{std::map<i8,unsigned long long>point,ray;};
  std::set<Axis>axis_set;
  for(const auto&group:block)for(const auto&c:group){
    for(const auto&[axis,e]:c.base)(void)e,axis_set.insert(axis);
    for(const auto&[axis,e]:c.loop)(void)e,axis_set.insert(axis);
  }
  std::vector<Axis>axis(axis_set.begin(),axis_set.end());
  std::map<Axis,size_t>axis_id;for(size_t i=0;i<axis.size();++i)axis_id[axis[i]]=i;
  std::vector<std::vector<Projection>>project(block.size(),std::vector<Projection>(axis.size()));
  for(size_t b=0;b<block.size();++b){
    std::vector<size_t>present(axis.size());
    for(const auto&c:block[b])for(const auto&[name,e]:c.base){size_t a=axis_id.at(name);++present[a];
      ++(get(c.loop,name)?project[b][a].ray:project[b][a].point)[e];
    }
    for(size_t a=0;a<axis.size();++a)if(present[a]<block[b].size())
      project[b][a].point[0]+=block[b].size()-present[a];
  }
  auto compatible=[](const Projection&a,const Projection&b){
    constexpr auto high=std::numeric_limits<unsigned long long>::max();unsigned long long answer=0;
    auto add=[&](unsigned long long x,unsigned long long y){
      if(x&&y&&(x>high/y||answer>high-x*y))answer=high;else if(answer!=high)answer+=x*y;};
    for(const auto&[e,n]:a.point)if(auto i=b.point.find(e);i!=b.point.end())add(n,i->second);
    for(const auto&[e,n]:a.point)for(const auto&[from,m]:b.ray)if(from<=e)add(n,m);
    for(const auto&[from,n]:a.ray)for(const auto&[e,m]:b.point)if(e>=from)add(n,m);
    unsigned long long ar=0,br=0;for(const auto&[e,n]:a.ray)(void)e,ar+=n;
    for(const auto&[e,n]:b.ray)(void)e,br+=n;
    add(ar,br);return answer;
  };
  BlockPairs answer;answer.total=block.size()*(block.size()-1)/2;
  for(size_t i=0;i<block.size();++i)for(size_t j=i+1;j<block.size();++j){
    std::vector<std::pair<unsigned long long,size_t>>rank;rank.reserve(axis.size());
    for(size_t a=0;a<axis.size();++a){auto count=compatible(project[i][a],project[j][a]);
      rank.emplace_back(count,a);
    }
    std::stable_sort(rank.begin(),rank.end());
    if(!rank.front().first){++answer.separated;continue;}
    BlockPair pair{i,j,axis[rank.front().second],rank.front().first,{}};
    for(const auto&[count,a]:rank)if(count<block[i].size()*(unsigned long long)block[j].size())
      pair.order.push_back(axis[a]);
    answer.unresolved.push_back(std::move(pair));
  }
  return answer;
}

struct CrossDistinct{bool ok=1;unsigned long long candidates=0,checked=0;};

//在多个坐标上递归分桶。一个锥对在每层恰好进入一个状态桶对，最后的小桶
//仍调用完整 Cone 相交判定；这是扫描线的符号化版本，不会漏掉或重复候选。
inline CrossDistinct crossDistinct(const std::vector<Cone>&a,const std::vector<Cone>&b,
  const std::vector<Axis>&order){
  using Index=std::vector<size_t>;using Key=std::pair<bool,i8>;CrossDistinct answer;
  auto add=[](unsigned long long&to,unsigned long long n){auto high=std::numeric_limits<unsigned long long>::max();
    to=to>high-n?high:to+n;};
  std::function<bool(Index,Index,size_t)>search=[&](Index left,Index right,size_t depth){
    if(left.empty()||right.empty())return true;
    constexpr size_t leaf_pairs=64;
    bool small=left.size()<=leaf_pairs/right.size();
    if(small||depth==order.size()){
      add(answer.candidates,left.size()*(unsigned long long)right.size());
      for(size_t i:left)for(size_t j:right){++answer.checked;DV witness;
        if(intersect(a[i],b[j],witness)){answer.ok=0;return false;}}
      return true;
    }
    const Axis&axis=order[depth];std::map<Key,Index>x,y;
    for(size_t i:left)x[{get(a[i].loop,axis)!=0,get(a[i].base,axis)}].push_back(i);
    for(size_t j:right)y[{get(b[j].loop,axis)!=0,get(b[j].base,axis)}].push_back(j);
    auto compatible=[](const Key&u,const Key&v){
      if(!u.first&&!v.first)return u.second==v.second;
      if(!u.first&&v.first)return u.second>=v.second;
      if(u.first&&!v.first)return v.second>=u.second;
      return true;
    };
    for(const auto&[kx,vx]:x)for(const auto&[ky,vy]:y)if(compatible(kx,ky))
      if(!search(vx,vy,depth+1))return false;
    return true;
  };
  Index left(a.size()),right(b.size());std::iota(left.begin(),left.end(),0);
  std::iota(right.begin(),right.end(),0);search(std::move(left),std::move(right),0);return answer;
}

struct BlockDistinct{
  bool ok=1;size_t blocks=0,families=0,nodes=0,cache=0,separated_pairs=0,fallback_pairs=0;
  unsigned long long cross_candidates=0,cross_checked=0;
  size_t failed_block=std::numeric_limits<size_t>::max();
  std::pair<size_t,size_t>failed_pair={std::numeric_limits<size_t>::max(),
    std::numeric_limits<size_t>::max()};
  unsigned workers=1;
};

using BlockMddProgress=std::function<void(size_t done,size_t total,size_t block,
  size_t families,size_t nodes,bool ok)>;

inline BlockDistinct distinctMddBlocks(const std::vector<std::vector<Cone>>&block,
  BlockMddProgress progress={}){
  BlockDistinct answer;answer.blocks=block.size();
  for(const auto&group:block)answer.families+=group.size();
  if(block.empty())return answer;
  answer.workers=std::max(1u,std::min<unsigned>((unsigned)block.size(),
    std::thread::hardware_concurrency()?std::thread::hardware_concurrency():1));
  std::vector<DistinctMdd>inside(block.size());std::atomic_size_t next=0,done=0;
  std::mutex callback_mutex;std::vector<std::thread>worker;
  for(unsigned w=0;w<answer.workers;++w)worker.emplace_back([&]{
    while(1){size_t i=next.fetch_add(1);if(i>=block.size())return;
      inside[i]=distinctMdd(block[i]);size_t completed=done.fetch_add(1)+1;
      if(progress){std::lock_guard lock(callback_mutex);
        progress(completed,block.size(),i,block[i].size(),inside[i].nodes,inside[i].ok);}
    }
  });
  for(auto&thread:worker)thread.join();
  for(size_t i=0;i<inside.size();++i){answer.nodes+=inside[i].nodes;answer.cache+=inside[i].cache;
    if(!inside[i].ok&&answer.ok)answer.ok=0,answer.failed_block=i;}
  if(!answer.ok)return answer;

  auto pairs=separateBlockPairs(block);answer.separated_pairs=pairs.separated;
  answer.fallback_pairs=pairs.unresolved.size();
  std::vector<CrossDistinct>cross(pairs.unresolved.size());next=0;worker.clear();
  for(unsigned w=0;w<std::min<unsigned>(answer.workers,(unsigned)cross.size());++w)
    worker.emplace_back([&]{while(1){size_t k=next.fetch_add(1);if(k>=cross.size())return;
      const auto&pair=pairs.unresolved[k];size_t a=pair.left,b=pair.right;
      if(block[a].size()<block[b].size())std::swap(a,b);
      cross[k]=crossDistinct(block[a],block[b],pair.order);
    }});
  for(auto&thread:worker)thread.join();
  for(size_t k=0;k<cross.size();++k){answer.cross_candidates+=cross[k].candidates;
    answer.cross_checked+=cross[k].checked;if(!cross[k].ok&&answer.ok){answer.ok=0;
      answer.failed_pair={pairs.unresolved[k].left,pairs.unresolved[k].right};}}
  return answer;
}

struct PackedDistinct{
  bool ok=1;size_t blocks=0,separated_pairs=0,recursive_pairs=0;
  unsigned workers=1;unsigned long long checked=0;
  size_t failed_left=std::numeric_limits<size_t>::max(),failed_right=std::numeric_limits<size_t>::max();
};

//PackedSupport 上的精确自交检查。块只是并行调度单位；块内与块间都沿
//相容坐标递归分桶，叶子才比较完整向量。它与 distinctMddBlocks 判断同一命题。
inline PackedDistinct distinctPacked(const PackedSupport&support,size_t block_size=32768){
  PackedDistinct answer;if(support.double_loop){answer.ok=0;return answer;}
  const size_t rows=support.rows(),axes=support.axis.size();
  answer.blocks=(rows+block_size-1)/block_size;if(!rows)return answer;
  answer.workers=std::max(1u,std::min<unsigned>((unsigned)answer.blocks,
    std::thread::hardware_concurrency()?std::thread::hardware_concurrency():1));
  std::vector<uint16_t>high(axes);
  for(size_t row=0;row<rows;++row)for(size_t a=0;a<axes;++a)
    high[a]=std::max(high[a],support.at(row,a));
  struct Counts{std::vector<uint32_t>fixed,ray;};
  std::vector<std::vector<Counts>>projection(answer.blocks,std::vector<Counts>(axes));
  for(auto&block:projection)for(size_t a=0;a<axes;++a){
    block[a].fixed.resize((size_t)high[a]+1);block[a].ray.resize((size_t)high[a]+1);}
  for(size_t row=0;row<rows;++row){size_t block=row/block_size;
    for(size_t a=0;a<axes;++a){auto&count=(support.loop[row]>>a&1ull)?
        projection[block][a].ray:projection[block][a].fixed;
      ++count[support.at(row,a)];}
  }
  auto add=[](unsigned long long&to,unsigned long long x,unsigned long long y){
    constexpr auto limit=std::numeric_limits<unsigned long long>::max();
    if(x&&y&&(x>limit/y||to>limit-x*y))to=limit;else if(to!=limit)to+=x*y;
  };
  auto compatible=[&](const Counts&x,const Counts&y){unsigned long long result=0,yray=0,xray=0;
    for(auto n:y.ray)yray+=n;
    for(auto n:x.ray)xray+=n;
    unsigned long long ray_prefix=0,fixed_suffix=0;for(auto n:y.fixed)fixed_suffix+=n;
    for(size_t e=0;e<x.fixed.size();++e){
      if(e<y.ray.size())ray_prefix+=y.ray[e];
      if(e<y.fixed.size())add(result,x.fixed[e],y.fixed[e]);
      add(result,x.fixed[e],ray_prefix);
    }
    for(size_t e=0;e<x.ray.size();++e){add(result,x.ray[e],fixed_suffix);
      if(e<y.fixed.size())fixed_suffix-=y.fixed[e];}
    add(result,xray,yray);return result;
  };
  auto selfCompatible=[&](const Counts&x){unsigned long long result=0,ray=0,prefix=0;
    for(auto n:x.ray)ray+=n;
    for(size_t e=0;e<x.fixed.size();++e){auto n=x.fixed[e];
      if(n>1){unsigned long long pairs=n*(unsigned long long)(n-1)/2;
        add(result,pairs,1);}
      if(e<x.ray.size())prefix+=x.ray[e];
      add(result,n,prefix);
    }
    if(ray>1){unsigned long long pairs=ray*(ray-1)/2;add(result,pairs,1);}
    return result;
  };
  struct Pair{size_t left=0,right=0;std::vector<size_t>order;};std::vector<Pair>pair;
  std::vector<std::vector<size_t>>self_order(answer.blocks);
  for(size_t b=0;b<answer.blocks;++b){std::vector<std::pair<unsigned long long,size_t>>rank;
    for(size_t a=0;a<axes;++a)rank.emplace_back(selfCompatible(projection[b][a]),a);
    std::stable_sort(rank.begin(),rank.end());for(auto [n,a]:rank)(void)n,self_order[b].push_back(a);
  }
  for(size_t i=0;i<answer.blocks;++i)for(size_t j=i+1;j<answer.blocks;++j){
    std::vector<std::pair<unsigned long long,size_t>>rank;rank.reserve(axes);
    for(size_t a=0;a<axes;++a)rank.emplace_back(compatible(projection[i][a],projection[j][a]),a);
    std::stable_sort(rank.begin(),rank.end());if(!rank.front().first){++answer.separated_pairs;continue;}
    Pair item{i,j,{}};for(auto [n,a]:rank)(void)n,item.order.push_back(a);
    pair.push_back(std::move(item));
  }
  answer.recursive_pairs=pair.size();

  using Index=std::vector<uint32_t>;struct Check{bool ok=1;unsigned long long checked=0;
    size_t left=std::numeric_limits<size_t>::max(),right=std::numeric_limits<size_t>::max();};
  auto run=[&](Index initial,const std::vector<size_t>&order,bool self,
    Index other=Index{})->Check{
    Check result;auto status=[&](uint32_t row,size_t a){return (uint32_t)support.at(row,a)|
      ((support.loop[row]>>a&1ull)?0x10000u:0u);};
    auto overlap=[](uint32_t x,uint32_t y){bool xr=x>>16,yr=y>>16;
      uint16_t xd=(uint16_t)x,yd=(uint16_t)y;if(!xr&&!yr)return xd==yd;
      if(!xr&&yr)return xd>=yd;
      if(xr&&!yr)return yd>=xd;
      return true;
    };
    auto intersects=[&](uint32_t x,uint32_t y){for(size_t a=0;a<axes;++a){
      bool xr=support.loop[x]>>a&1ull,yr=support.loop[y]>>a&1ull;
      auto xd=support.at(x,a),yd=support.at(y,a);
      if((!xr&&!yr&&xd!=yd)||(!xr&&yr&&xd<yd)||(xr&&!yr&&yd<xd))return false;
      }return true;};
    std::function<bool(Index,Index,size_t)>cross;
    cross=[&](Index left,Index right,size_t depth){if(left.empty()||right.empty())return true;
      if(left.size()<=64/right.size()||depth==order.size()){
        for(uint32_t x:left)for(uint32_t y:right){++result.checked;
          if(intersects(x,y)){result.left=x;result.right=y;return result.ok=false;}}return true;}
      size_t a=order[depth];std::map<uint32_t,Index>lx,ry;
      for(auto row:left)lx[status(row,a)].push_back(row);
      for(auto row:right)ry[status(row,a)].push_back(row);
      for(const auto&[x,vx]:lx)for(const auto&[y,vy]:ry)
        if(overlap(x,y)&&!cross(vx,vy,depth+1))return false;
      return true;
    };
    std::function<bool(Index,size_t)>within=[&](Index rows,size_t depth){if(rows.size()<2)return true;
      if(rows.size()<=12||depth==order.size()){
        for(size_t i=0;i<rows.size();++i)for(size_t j=i+1;j<rows.size();++j){++result.checked;
          if(intersects(rows[i],rows[j])){result.left=rows[i];result.right=rows[j];
            return result.ok=false;}}return true;}
      size_t a=order[depth];std::map<uint32_t,Index>bucket;
      for(auto row:rows)bucket[status(row,a)].push_back(row);
      for(const auto&[key,value]:bucket){(void)key;if(!within(value,depth+1))return false;}
      for(auto i=bucket.begin();i!=bucket.end();++i)for(auto j=std::next(i);j!=bucket.end();++j)
        if(overlap(i->first,j->first)&&!cross(i->second,j->second,depth+1))return false;
      return true;
    };
    if(self)within(std::move(initial),0);else cross(std::move(initial),std::move(other),0);return result;
  };
  const size_t tasks=answer.blocks+pair.size();std::vector<Check>check(tasks);
  std::atomic_size_t next=0;std::vector<std::thread>worker;
  for(unsigned w=0;w<std::min<unsigned>(answer.workers,(unsigned)tasks);++w)worker.emplace_back([&]{
    while(1){size_t task=next.fetch_add(1);if(task>=tasks)return;
      if(task<answer.blocks){size_t begin=task*block_size,end=std::min(rows,begin+block_size);
        Index index(end-begin);std::iota(index.begin(),index.end(),(uint32_t)begin);
        check[task]=run(std::move(index),self_order[task],true);
      }else{const Pair&p=pair[task-answer.blocks];size_t lb=p.left*block_size,le=std::min(rows,lb+block_size);
        size_t rb=p.right*block_size,re=std::min(rows,rb+block_size);Index left(le-lb),right(re-rb);
        std::iota(left.begin(),left.end(),(uint32_t)lb);std::iota(right.begin(),right.end(),(uint32_t)rb);
        check[task]=run(std::move(left),p.order,false,std::move(right));
      }
    }
  });
  for(auto&thread:worker)thread.join();
  for(const auto&item:check){answer.ok&=item.ok;answer.checked+=item.checked;
    if(!item.ok&&answer.failed_left==std::numeric_limits<size_t>::max())
      answer.failed_left=item.left,answer.failed_right=item.right;}
  return answer;
}

inline bool collisionAt(const std::vector<Cone>&a,size_t current,size_t&left,DV&witness){
  if(current>=a.size())return 0;
  for(const auto&[axis,count]:a[current].loop)if(count>1){
    left=current;witness=a[current].base;++witness[axis];return 1;
  }
  for(size_t i=0;i<current;++i){DV w;if(intersect(a[i],a[current],w)){left=i;witness=std::move(w);return 1;}}
  return 0;
}

inline i8 minimum(const Cone&c){
  i8 ans=1;
  for(const auto&[axis,e]:c.base){
    i8 p=0;
    try{p=std::stoull(axis);}catch(...){return std::numeric_limits<i8>::max();}
    for(i8 k=0;k<e;++k){
      if(ans>std::numeric_limits<i8>::max()/p)return std::numeric_limits<i8>::max();
      ans*=p;
    }
  }
  return ans;
}

inline i8 minimum(const std::vector<Cone>&a){
  i8 ans=std::numeric_limits<i8>::max();for(const auto&c:a)ans=std::min(ans,minimum(c));return ans;
}

}//namespace construction_frontend
