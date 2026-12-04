#pragma once
/*
Covering System 形式化验证程序。
更详细的内容请看我的文章。

使用要求：
所有的数字都需要在 ull 范围内，即为 1.8e19。

实现原理：
通过具体模拟树的行为。

v2 目前实现两条验证路线：
1. plus 展示有限树与递归树的符号推理，sub 展示普通有限树的集合推理；
2. 不展开箭头，检查简单 Z 递归骨架的模互异与有限退出覆盖。

有限退出覆盖不等于已经给出了有限覆盖系统；
具体截断深度与收尾以后作为独立证书检查。
*/
#include<bits/stdc++.h>
using i8=unsigned long long;

struct I0{};//空集 ∅
struct I1{};//全集 Z
class Tree;//节点（树）
class Forest;//算式（并）
using Tp=std::unique_ptr<Tree>;
using Fp=std::unique_ptr<Forest>;
using Node=std::variant<I0,I1,Tp,Fp>;


/*
如果 is_rec==0，存储 n(son[0],...,son[n-1])。
如果 is_rec==1，pos 分支递归，son[pos] 固定为空占位；
其余分支存储 n↑(son[0],...,son[pos-1],son[pos+1],...)。
*/
class Tree{
public:
  i8 n;//(mod n)
  std::string axis;//素因子/素理想身份；n 只表示该坐标的分叉数
  bool is_rec;//是否是递归结构
  i8 pos;//递归元素位置
  std::vector<Node>son;//子节点：0,1,...,n-1
  Tree():n(0),is_rec(0),pos(0){}
  Tree(i8 N,bool IS_REC=0,i8 POS=-1ull,std::string AXIS=""):
    n(N),axis(AXIS.empty()?std::to_string(N):std::move(AXIS)),is_rec(IS_REC),son(N){
    pos=(POS==-1ull)?n-1:POS;
  }
  inline Node&operator[](i8 i){return son.at(i);}
  inline const Node&operator[](i8 i)const{return son.at(i);}
};

/*
算式信息
存储的是类似 son[0]+son[1]+son[2] 的东西
*/
class Forest{
public:
  std::multimap<i8,Tp>son;
};


/*
输入
简记 n_{[pos]branch} 为只有 branch 有值。
2↑:=2↑(1) , 3↑:=3↑(1,2↑)
*/
class Parser{
private:
  std::string a;
  size_t pos=0;

  static inline void replaceAll(std::string&s,const std::string&x,const std::string&y){
    for(size_t p=0;(p=s.find(x,p))!=std::string::npos;p+=y.size())
      s.replace(p,x.size(),y);
  }

  /*
  covering.md 把树路径写在箭头前：p_w 与 p_w↑A。内核原来的
  紧凑语法是逐层 p_i 以及 p↑_i A。这里只做无损的词法展开，
  例如 2_{10} -> 2_12_0，5_3↑2↑ -> 5↑_32↑。
  p>10 时路径用逗号，如 13_{3,12,0}。
  */
  static std::string normalizePathNotation(const std::string&source){
    auto digits=[](i8 p,const std::string&word){
      std::vector<i8>answer;std::string token;bool comma=word.find(',')!=std::string::npos;
      auto push=[&]{
        if(token.empty())throw std::runtime_error("[路径记号] 空分支");
        i8 d=std::stoull(token);if(d>=p)throw std::runtime_error("[路径记号] 分支越界");
        answer.push_back(d);token.clear();
      };
      for(unsigned char c:word){
        if(std::isdigit(c)){
          if(!comma&&p<=10){answer.push_back(c-'0');if(answer.back()>=p)
            throw std::runtime_error("[路径记号] 分支越界");}
          else token+=(char)c;
        }else if(c==',')push();
        else if(!std::isspace(c))throw std::runtime_error("[路径记号] 非法字符");
      }
      if(!token.empty())push();
      if(answer.empty())throw std::runtime_error("[路径记号] 路径为空");
      return answer;
    };
    auto expand=[](i8 p,const std::string&head,const std::vector<i8>&path,bool recursive){
      std::string answer;auto fixed=[&](i8 d){answer+=head+"_{"+std::to_string(d)+"}";};
      if(!recursive){for(i8 d:path)fixed(d);return answer;}
      size_t exit=0;while(exit<path.size()&&path[exit]==p-1)fixed(path[exit++]);
      if(exit==path.size())throw std::runtime_error("[路径记号] 递归路径必须含一个退出分支");
      answer+=head+"^_{"+std::to_string(path[exit++])+"}";
      while(exit<path.size())fixed(path[exit++]);
      return answer;
    };

    std::string answer;
    for(size_t i=0;i<source.size();){
      if(!std::isdigit((unsigned char)source[i])&&source[i]!='*'&&source[i]!='['){answer+=source[i++];continue;}
      size_t begin=i; i8 p=0;
      if(source[i]=='['){
        size_t close=source.find(']',i),bar=source.find('|',i);
        // [k] inside a recursive subscript is not a named-axis head.
        if(close==std::string::npos||bar==std::string::npos||bar>close){answer+=source[i++];continue;}
        std::string number=source.substr(bar+1,close-bar-1);
        if(number.empty()||!std::all_of(number.begin(),number.end(),[](unsigned char c){return std::isdigit(c);}))
          throw std::runtime_error("[axis] Expected arity after '|'");
        p=std::stoull(number);i=close+1;
      }else{
        while(i<source.size()&&source[i]=='*')++i;
        size_t number=i;while(i<source.size()&&std::isdigit((unsigned char)source[i]))++i;
        if(i==number){answer.append(source,begin,i-begin);continue;}
        p=std::stoull(source.substr(number,i-number));
        if(i<source.size()&&source[i]=='@'){
          ++i;while(i<source.size()&&std::isdigit((unsigned char)source[i]))++i;
        }
      }
      std::string head=source.substr(begin,i-begin);
      if(i==source.size()||source[i]!='_'){answer+=head;continue;}
      size_t underscore=i++;
      std::string word;bool braced=i<source.size()&&source[i]=='{';
      if(braced){
        size_t close=source.find('}',++i);if(close==std::string::npos)
          throw std::runtime_error("[路径记号] 缺少 '}'");
        word=source.substr(i,close-i);i=close+1;
      }else{
        size_t word_begin=i;while(i<source.size()&&std::isdigit((unsigned char)source[i]))++i;
        word=source.substr(word_begin,i-word_begin);
      }
      bool recursive=i<source.size()&&source[i]=='^';
      //不带花括号的有限 n_t 保留给旧的“模数-代表元”缩写。
      if(!braced&&!recursive){answer.append(source,begin,i-begin);continue;}
      if(recursive)++i;
      if(p<=1)throw std::runtime_error("[路径记号] 树的分叉数必须大于 1");
      try{answer+=expand(p,head,digits(p,word),recursive);}
      catch(...){(void)underscore;throw;}
    }
    return answer;
  }
  inline bool end(){skip();return pos==a.size();}
  //跳过无意义字符
  inline void skip(){
    while(pos<a.size()){
      unsigned char c=a[pos];
      if(std::isdigit(c)||strchr(",|^_+={}()[]*@",c))return;
      ++pos;
    }
  }
  inline char peek(){skip();return pos<a.size()?a[pos]:'\0';}
  //检测后方字符是否匹配
  inline bool match(char ch){
    skip();
    if(pos<a.size()&&a[pos]==ch){++pos;return 1;}
    return 0;
  }
  //读取数字
  inline i8 readNumber(){
    skip();
    if(pos>=a.size()||!std::isdigit((unsigned char)a[pos]))
      throw std::runtime_error("[readNumber] Expected a number at "+std::to_string(pos));
    i8 num=0;
    while(pos<a.size()&&std::isdigit((unsigned char)a[pos])){
      i8 x=a[pos++]-'0';
      if(num>(std::numeric_limits<i8>::max()-x)/10)
        throw std::runtime_error("[readNumber] Integer overflow");
      num=num*10+x;
    }
    return num;
  }

  //分解缩写：把 n_t 分解为各素数树上的一条链
  inline Tp makeChain(i8 n,i8 t,Node tree){
    for(i8 p=2;p<=n/p;++p){
      if(n%p)continue;
      i8 cnt=0,x=1;
      while(n%p==0)n/=p,x*=p,++cnt;
      while(cnt--){
        auto tp=std::make_unique<Tree>(p);
        x/=p;
        (*tp)[t/x%p]=std::move(tree);
        tree=std::move(tp);
      }
    }
    if(n>1){
      auto tp=std::make_unique<Tree>(n);
      (*tp)[t%n]=std::move(tree);
      tree=std::move(tp);
    }
    auto ptr=std::get_if<Tp>(&tree);
    if(!ptr)throw std::runtime_error("[makeChain] Empty factorization");
    return std::move(*ptr);
  }

  //读取子节点
  Node readNode(){
    skip();
    if(peek()=='*'||peek()=='['){
      auto tree=readTree();
      if(!match('+'))return tree;
      auto forest=readForest();forest->son.emplace(tree->n,std::move(tree));return forest;
    }
    if(!std::isdigit((unsigned char)peek()))
      throw std::runtime_error("[readNode] Unexpected character at "+std::to_string(pos));
    size_t old_pos=pos;
    i8 num=readNumber();
    if(num==0)return I0{};
    if(num==1)return I1{};
    pos=old_pos;
    auto tree=readTree();
    if(!match('+'))return tree;
    auto forest=readForest();
    forest->son.emplace(tree->n,std::move(tree));
    return forest;
  }

  //读取节点（树）
  Tp readTree(){
    std::string axis;
    i8 n=0;
    if(match('[')){
      size_t bar=a.find('|',pos),close=a.find(']',pos);
      if(bar==std::string::npos||close==std::string::npos||bar>=close||bar==pos)
        throw std::runtime_error("[axis] Expected [identity|arity]");
      axis=a.substr(pos,bar-pos);pos=bar+1;n=readNumber();
      if(!match(']'))throw std::runtime_error("[axis] Expected ']'");
    }else{
      i8 instance=1;while(match('*'))++instance;
      n=readNumber();
      if(match('@')){
        if(instance!=1)throw std::runtime_error("[axis] Use either stars or @number");
        instance=readNumber();
        if(instance==0)throw std::runtime_error("[axis] Axis numbering starts at 1");
      }
      if(instance>1)axis=std::to_string(n)+"@"+std::to_string(instance);
    }
    i8 rec_pos=n?n-1:0,branch=0;
    bool is_rec=match('^'),is_branch=0;
    if(n<=1)throw std::runtime_error("[readTree] Tree arity must be > 1");

    //检查：指定递归元素位置 & 仅有一个分支
    //短下标只读一个数字，因此 5↑_32↑ 表示 5↑_3 乘 2↑
    if(match('_')){
      if(match('{')){
        if(is_rec&&match('[')){
          rec_pos=readNumber();
          if(!match(']'))throw std::runtime_error("[readTree] Expected ']'");
        }
        if(std::isdigit((unsigned char)peek()))branch=readNumber(),is_branch=1;
        if(!match('}'))throw std::runtime_error("[readTree] Expected '}'");
      }else{
        if(!std::isdigit((unsigned char)peek()))
          throw std::runtime_error("[readTree] Expected a short subscript");
        branch=a[pos++]-'0';is_branch=1;
      }
      if(is_branch){
        if(branch>=n)throw std::runtime_error("[readTree] Branch is out of range");
        skip();
        Node tree=(std::isdigit((unsigned char)peek())||peek()=='*'||peek()=='[')?(Node)readTree():(Node)I1{};
        if(is_rec){
          if(rec_pos>=n||branch==rec_pos)
            throw std::runtime_error("[readTree] Invalid recursive branch");
          auto tp=std::make_unique<Tree>(n,1,rec_pos,axis);
          (*tp)[branch]=std::move(tree);
          return tp;
        }
        if(axis.empty())return makeChain(n,branch,std::move(tree));
        auto tp=std::make_unique<Tree>(n,0,-1ull,axis);
        (*tp)[branch]=std::move(tree);return tp;
      }
    }
    is_rec|=match('^');//兼容 5^↑ 归一化后的两个 ^
    if(is_rec&&rec_pos>=n)throw std::runtime_error("[readTree] Recursive position is out of range");

    //读取子节点
    auto tree=std::make_unique<Tree>(n,is_rec,rec_pos,axis);
    if(!match('(')){
      if(is_rec&&n==2){
        (*tree)[!rec_pos]=I1{};
        return tree;
      }
      if(is_rec&&n==3){
        auto t2=std::make_unique<Tree>(2,1);
        (*t2)[0]=I1{};
        std::vector<i8>branchs;
        for(i8 i=0;i<n;++i)if(i!=rec_pos)branchs.push_back(i);
        (*tree)[branchs[0]]=I1{};
        (*tree)[branchs[1]]=std::move(t2);
        return tree;
      }
      throw std::runtime_error("[readTree] Expected '('");
    }

    bool first=1;
    for(i8 i=0;i<n;++i){
      if(is_rec&&i==rec_pos)continue;
      if(!first&&!match(',')&&!match('|'))
        throw std::runtime_error("[readTree] Expected ','");
      first=0;
      (*tree)[i]=readNode();
    }
    if(!match(')'))throw std::runtime_error("[readTree] Expected ')'");
    return tree;
  }

  //读取森林
  Fp readForest(){
    auto forest=std::make_unique<Forest>();
    while(1){
      auto tree=readTree();
      forest->son.emplace(tree->n,std::move(tree));
      if(!match('+'))break;
    }
    return forest;
  }

public:
  Parser(const std::string&str):a(str){
    // Left superscript stars identify a different axis, never multiplication.
    a=std::regex_replace(a,std::regex(R"(\{\s*\}\s*\^\s*\{\s*(\*+)\s*\}\s*(\{\s*\})?)"),"$1");
    a=std::regex_replace(a,std::regex(R"(\{\s*\}\s*\^\s*(\*+)\s*(\{\s*\})?)"),"$1");
    a=std::regex_replace(a,std::regex(R"(\^\s*\{\s*\\uparrow\s*\})"),"^");
    replaceAll(a,"\\uparrow","^");
    replaceAll(a,"↑","^");
    replaceAll(a,"\\_","_");
    a=std::regex_replace(a,std::regex(R"(\s+)"),"");
    while(a.find("^^")!=std::string::npos)replaceAll(a,"^^","^");
    a=normalizePathNotation(a);
  }
  inline Fp parse(){
    auto forest=readForest();
    match('=');//旧程序要求 =，新程序允许省略
    if(!end())throw std::runtime_error("[parse] Unexpected suffix at "+std::to_string(pos));
    return forest;
  }
};


//输出
std::ostream&operator<<(std::ostream&os,const Node&u);
std::ostream&operator<<(std::ostream&os,const Tree&tree);
std::ostream&operator<<(std::ostream&os,const Forest&forest);
std::ostream&operator<<(std::ostream&os,const Node&u){
  if(std::holds_alternative<I0>(u))return os<<0;
  if(std::holds_alternative<I1>(u))return os<<1;
  if(auto p=std::get_if<Tp>(&u))return os<<**p;
  return os<<**std::get_if<Fp>(&u);
}
std::ostream&operator<<(std::ostream&os,const Tree&tree){
  if(tree.axis==std::to_string(tree.n))os<<tree.n;
  else if(tree.axis==std::to_string(tree.n)+"@2")os<<"*"<<tree.n;
  else if(tree.axis.rfind(std::to_string(tree.n)+"@",0)==0)os<<tree.axis;
  else os<<"["<<tree.axis<<"|"<<tree.n<<"]";
  if(tree.is_rec){
    os<<"↑";
    if(tree.pos!=tree.n-1)os<<"_{["<<tree.pos<<"]}";
  }
  os<<"(";
  bool first=1;
  for(i8 i=0;i<tree.n;++i){
    if(tree.is_rec&&i==tree.pos)continue;
    if(!first)os<<",";
    first=0;os<<tree[i];
  }
  return os<<")";
}
std::ostream&operator<<(std::ostream&os,const Forest&forest){
  bool first=1;
  for(const auto&[n,tree]:forest.son){
    (void)n;
    if(!first)os<<"+";
    first=0;os<<*tree;
  }
  return os;
}


/*
复制与比较

解析树使用 unique_ptr，所以不能依赖默认复制。
plus/sub 的推理不应该破坏原输入，故在这里明确写出深复制；
以后 MDD 使用共享 NodeId 时，这一层仍可保留给原始语法树。
*/
Node copy(const Node&u);
Tp copy(const Tree&tree){
  auto ans=std::make_unique<Tree>(tree.n,tree.is_rec,tree.pos,tree.axis);
  for(i8 i=0;i<tree.n;++i)(*ans)[i]=copy(tree[i]);
  return ans;
}
Fp copy(const Forest&forest){
  auto ans=std::make_unique<Forest>();
  for(const auto&[n,tree]:forest.son)ans->son.emplace(n,copy(*tree));
  return ans;
}
Node copy(const Node&u){
  if(std::holds_alternative<I0>(u))return I0{};
  if(std::holds_alternative<I1>(u))return I1{};
  if(auto p=std::get_if<Tp>(&u))return copy(**p);
  return copy(**std::get_if<Fp>(&u));
}

bool equal(const Node&a,const Node&b);
bool equal(const Tree&a,const Tree&b){
  if(a.n!=b.n||a.axis!=b.axis||a.is_rec!=b.is_rec||a.pos!=b.pos)return 0;
  for(i8 i=0;i<a.n;++i)if(!equal(a[i],b[i]))return 0;
  return 1;
}
bool equal(const Forest&a,const Forest&b){
  if(a.son.size()!=b.son.size())return 0;
  auto i=a.son.begin(),j=b.son.begin();
  for(;i!=a.son.end();++i,++j)
    if(i->first!=j->first||!equal(*i->second,*j->second))return 0;
  return 1;
}
bool equal(const Node&a,const Node&b){
  if(a.index()!=b.index())return 0;
  if(a.index()<=1)return 1;
  if(auto p=std::get_if<Tp>(&a))return equal(**p,**std::get_if<Tp>(&b));
  return equal(**std::get_if<Fp>(&a),**std::get_if<Fp>(&b));
}

std::string show(const Node&u){
  std::ostringstream os;os<<u;return os.str();
}
std::string show(const Tree&tree){
  std::ostringstream os;os<<tree;return os.str();
}


/*
简化

普通树满足 p(A,A,...,A)=A。

箭头保存的是“递归分支回到当前结构”的符号回边，而不是预先展开好的无穷并。
所以递归树的所有内部出口均满时，递归分支也只会回到同一个满结构：
  p↑(1,...,1)=1。
所有内部出口均空时同理有 p↑(0,...,0)=0。

一般的 p↑(A,...,A) 不在这里直接缩成 A；只有 finite_exit=1 明确要求
忽略永不退出的回边时，才沿用普通树的完整兄弟合并规则。
*/
Node simplify(Node u,bool finite_exit=0);
Node simplify(Tp tree,bool finite_exit=0){
  //先从里到外化简；这样 2↑、3↑ 等重复子结构在进入外层运算前已经归约。
  for(i8 i=0;i<tree->n;++i)
    if(!tree->is_rec||i!=tree->pos)
      (*tree)[i]=simplify(std::move((*tree)[i]),finite_exit);

  std::vector<i8>branch;
  for(i8 i=0;i<tree->n;++i)
    if(!tree->is_rec||i!=tree->pos)branch.push_back(i);
  if(branch.empty())return I0{};

  if(tree->is_rec){
    bool full=1,empty=1;
    for(i8 i:branch){
      full&=std::holds_alternative<I1>((*tree)[i]);
      empty&=std::holds_alternative<I0>((*tree)[i]);
    }
    if(full)return I1{};
    if(empty)return I0{};
  }

  bool same=1;
  for(size_t i=1;i<branch.size();++i)
    same&=equal((*tree)[branch[0]],(*tree)[branch[i]]);
  if(!same)return tree;

  if(tree->is_rec&&!finite_exit)return tree;
  return std::move((*tree)[branch[0]]);
}

Node simplify(Node u,bool finite_exit){
  if(u.index()<=1)return u;
  if(auto tree=std::get_if<Tp>(&u))
    return simplify(std::move(*tree),finite_exit);

  //Forest 的儿子原本都是 Tree；内部化简成 0 时删去，成 1 时整个并为 1。
  auto old=std::move(*std::get_if<Fp>(&u));
  auto ans=std::make_unique<Forest>();
  for(auto&[n,tree]:old->son){
    Node term=simplify(std::move(tree),finite_exit);
    if(std::holds_alternative<I1>(term))return I1{};
    if(auto p=std::get_if<Tp>(&term))ans->son.emplace(n,std::move(*p));
  }
  if(ans->son.empty())return I0{};
  if(ans->son.size()==1){
    auto i=ans->son.begin();
    return std::move(i->second);
  }
  return ans;
}


/*
加法模式计算

目标是把 A+B 写成一棵可以继续合并的树：
1. 0+A=A，1+A=1；
2. 同根树逐分支相加；
3. 不同坐标时，把左式分配到右树的每一个完整分支：
     A+p(B0,...,B[p-1])
       =p(A+B0,...,A+B[p-1]).

若右树是箭头，第 3 条仍然成立，不过递归分支不是被遗漏了，而是回到
“A+这棵箭头树”本身。因此结果仍可保存为一棵箭头树，只计算它的实际出口。

若递归树需要和同坐标的普通树相加，则只把递归回边展开一层：
  p↑(A0,...)+p(B0,...,Bpos,...)
    =p(A0+B0,...,p↑(A0,...)+Bpos,...).
右侧递归调用进入普通树的一个真子节点，所以不会盲目无限展开。
*/
Node plus(const Node&a,const Node&b,bool finite_exit=0,std::string*expanded=nullptr);

Node pack(const Tree&a,const Tree&b){
  auto forest=std::make_unique<Forest>();
  forest->son.emplace(a.n,copy(a));
  forest->son.emplace(b.n,copy(b));
  return forest;
}

Node plus(const Tree&a,const Tree&b,bool finite_exit,std::string*expanded=nullptr){
  bool same_axis=a.axis==b.axis;
  bool aligned=same_axis&&a.n==b.n&&a.is_rec==b.is_rec&&a.pos==b.pos;
  if(aligned){
    auto ans=std::make_unique<Tree>(a.n,a.is_rec,a.pos,a.axis);
    for(i8 i=0;i<a.n;++i){
      if(a.is_rec&&i==a.pos)continue;
      (*ans)[i]=plus(a[i],b[i],finite_exit);
    }
    if(expanded)*expanded=show(*ans);
    return simplify(std::move(ans),finite_exit);
  }

  //同坐标的“递归树 + 普通树”：把回边按需展开一层，再逐分支计算。
  if(same_axis&&a.n==b.n&&a.is_rec!=b.is_rec){
    const Tree&rec=a.is_rec?a:b;
    const Tree&plain=a.is_rec?b:a;
    auto ans=std::make_unique<Tree>(rec.n,0,-1ull,rec.axis);
    for(i8 i=0;i<rec.n;++i){
      if(i==rec.pos){
        Node loop=copy(rec);
        (*ans)[i]=plus(loop,plain[i],finite_exit);
      }else (*ans)[i]=plus(rec[i],plain[i],finite_exit);
    }
    if(expanded)*expanded=show(*ans);
    return simplify(std::move(ans),finite_exit);
  }

  //两个递归结构若回边位置不同，当前语法无法用一棵箭头树表示其并。
  if(same_axis)return pack(a,b);

  auto ans=std::make_unique<Tree>(b.n,b.is_rec,b.pos,b.axis);
  Node left=simplify(copy(a),finite_exit);
  for(i8 i=0;i<b.n;++i){
    if(b.is_rec&&i==b.pos)continue;
    (*ans)[i]=plus(left,b[i],finite_exit);
  }
  if(expanded)*expanded=show(*ans);
  return simplify(std::move(ans),finite_exit);
}

Node plus(const Node&a,const Node&b,bool finite_exit,std::string*expanded){
  if(std::holds_alternative<I1>(a)||std::holds_alternative<I1>(b))return I1{};
  if(std::holds_alternative<I0>(a))return simplify(copy(b),finite_exit);
  if(std::holds_alternative<I0>(b))return simplify(copy(a),finite_exit);

  if(auto f=std::get_if<Fp>(&a)){
    Node ans=copy(b);
    for(const auto&[n,tree]:(**f).son){
      (void)n;Node term=copy(*tree);
      ans=plus(term,ans,finite_exit);
    }
    return ans;
  }
  if(auto f=std::get_if<Fp>(&b)){
    Node ans=copy(a);
    for(const auto&[n,tree]:(**f).son){
      (void)n;Node term=copy(*tree);
      ans=plus(ans,term,finite_exit);
    }
    return ans;
  }
  return plus(**std::get_if<Tp>(&a),**std::get_if<Tp>(&b),finite_exit,expanded);
}

struct Proof{
  std::vector<std::string>step;
};

Node plus(const Forest&forest,Proof*proof=nullptr,bool finite_exit=0){
  Node ans=I0{};size_t k=0;
  if(proof)proof->step.push_back("U_0 = 0");
  for(const auto&[n,tree]:forest.son){
    (void)n;
    std::string expanded;
    Node term=copy(*tree),next=plus(ans,term,finite_exit,&expanded);
    if(proof){
      std::string line="U_"+std::to_string(++k)+" = ("+show(ans)+") + ("+show(term)+")";
      if(!expanded.empty()&&expanded!=show(next))line+="\n    = "+expanded;
      line+="\n    = "+show(next);
      proof->step.push_back(std::move(line));
    }
    ans=std::move(next);
  }
  return ans;
}


/*
减法模式计算

与 plus 累计“已经覆盖”相反，sub 从全集开始维护“尚未覆盖”：
  R0=1,
  R[k+1]=R[k]-A[k].

使用规则：
1. 0-A=0，A-0=A，A-1=0；
2. 同根树逐分支相减；
3. A-p(B0,...,B[p-1])
     =p(A-B0,...,A-B[p-1])，前提是 A 不依赖该 p 坐标；
4. A-(B+C)=(A-B)-C；
5. (A+B)-C=(A-C)+(B-C).

箭头的补集还包含无限递归尾，所以严格无限语义暂不对箭头做 sub；
finite_exit=1 时才允许按有限退出类型计算。
*/
Node sub(const Node&a,const Node&b,bool finite_exit=0,std::string*expanded=nullptr);

Node sub(const Tree&a,const Tree&b,bool finite_exit,std::string*expanded=nullptr){
  bool same_axis=a.axis==b.axis;
  bool aligned=same_axis&&a.n==b.n&&a.is_rec==b.is_rec&&a.pos==b.pos;
  if(aligned){
    auto ans=std::make_unique<Tree>(a.n,a.is_rec,a.pos,a.axis);
    for(i8 i=0;i<a.n;++i){
      if(a.is_rec&&i==a.pos)continue;
      (*ans)[i]=sub(a[i],b[i],finite_exit);
    }
    if(expanded)*expanded=show(*ans);
    return simplify(std::move(ans),finite_exit);
  }
  if(same_axis)
    throw std::runtime_error("[sub] Same coordinate has incompatible tree shapes");
  if(b.is_rec&&!finite_exit)
    throw std::runtime_error("[sub] Recursive tail needs a finite-exit or truncation certificate");

  auto ans=std::make_unique<Tree>(b.n,b.is_rec,b.pos,b.axis);
  Node left=copy(a);
  for(i8 i=0;i<b.n;++i){
    if(b.is_rec&&i==b.pos)continue;
    (*ans)[i]=sub(left,b[i],finite_exit);
  }
  if(expanded)*expanded=show(*ans);
  return simplify(std::move(ans),finite_exit);
}

Node sub(const Node&a,const Node&b,bool finite_exit,std::string*expanded){
  if(std::holds_alternative<I0>(a)||std::holds_alternative<I1>(b))return I0{};
  if(std::holds_alternative<I0>(b))return copy(a);

  //先处理右侧的并：A-(B+C)=(A-B)-C。
  if(auto f=std::get_if<Fp>(&b)){
    Node ans=copy(a);
    for(const auto&[n,tree]:(**f).son){
      (void)n;Node term=copy(*tree);
      ans=sub(ans,term,finite_exit);
    }
    return ans;
  }
  //再处理左侧的并：(A+B)-C=(A-C)+(B-C)。
  if(auto f=std::get_if<Fp>(&a)){
    Node ans=I0{};
    for(const auto&[n,tree]:(**f).son){
      (void)n;Node term=copy(*tree);
      Node part=sub(term,b,finite_exit);
      ans=plus(ans,part,finite_exit);
    }
    return ans;
  }

  if(auto A=std::get_if<Tp>(&a))
    return sub(**A,**std::get_if<Tp>(&b),finite_exit,expanded);

  //此时 a=1，沿 b 的完整分支计算补集。
  const Tree&B=**std::get_if<Tp>(&b);
  if(B.is_rec&&!finite_exit)
    throw std::runtime_error("[sub] Recursive tail needs a finite-exit or truncation certificate");
  auto ans=std::make_unique<Tree>(B.n,B.is_rec,B.pos,B.axis);
  for(i8 i=0;i<B.n;++i){
    if(B.is_rec&&i==B.pos)continue;
    Node one=I1{};
    (*ans)[i]=sub(one,B[i],finite_exit);
  }
  if(expanded)*expanded=show(*ans);
  return simplify(std::move(ans),finite_exit);
}

Node sub(const Forest&forest,Proof*proof=nullptr,bool finite_exit=0){
  Node ans=I1{};size_t k=0;
  if(proof)proof->step.push_back("R_0 = 1");
  for(const auto&[n,tree]:forest.son){
    (void)n;
    std::string expanded;
    Node term=copy(*tree),next=sub(ans,term,finite_exit,&expanded);
    if(proof){
      std::string line="R_"+std::to_string(++k)+" = ("+show(ans)+") - ("+show(term)+")";
      if(!expanded.empty()&&expanded!=show(next))line+="\n    = "+expanded;
      line+="\n    = "+show(next);
      proof->step.push_back(std::move(line));
    }
    ans=std::move(next);
  }
  return ans;
}

void report(const Proof&proof){
  for(const auto&line:proof.step)std::cout<<line<<"\n";
}


//深度族：base + sum(loop[axis]*e_axis)，坐标身份与分叉数必须分开
using Axis=std::string;
using DV=std::map<Axis,i8>;
struct Cone{
  DV base;
  std::map<Axis,int>loop;
  std::string from;
};

inline i8 get(const DV&a,const Axis&p){
  auto i=a.find(p);return i==a.end()?0:i->second;
}
inline int get(const std::map<Axis,int>&a,const Axis&p){
  auto i=a.find(p);return i==a.end()?0:i->second;
}

void collect(const Node&u,Cone now,std::vector<Cone>&ans);
void collect(const Tree&tree,Cone now,std::vector<Cone>&ans){
  for(i8 i=0;i<tree.n;++i){
    if(tree.is_rec&&i==tree.pos)continue;
    Cone next=now;
    ++next.base[tree.axis];
    if(tree.is_rec)++next.loop[tree.axis];
    next.from+=(next.from.empty()?"":" -> ")+tree.axis
      +(tree.is_rec?"↑[":"[")+std::to_string(i)+"]";
    collect(tree[i],std::move(next),ans);
  }
}
void collect(const Forest&forest,Cone now,std::vector<Cone>&ans){
  for(const auto&[n,tree]:forest.son){(void)n;collect(*tree,now,ans);}
}
void collect(const Node&u,Cone now,std::vector<Cone>&ans){
  if(std::holds_alternative<I0>(u))return;
  if(std::holds_alternative<I1>(u)){ans.push_back(std::move(now));return;}
  if(auto p=std::get_if<Tp>(&u))collect(**p,std::move(now),ans);
  else collect(**std::get_if<Fp>(&u),std::move(now),ans);
}

//判断两个正交半无限深度族是否相交，并给出一个碰撞向量
bool intersect(const Cone&a,const Cone&b,DV&witness){
  std::set<Axis>axis;
  for(auto[x,y]:a.base)axis.insert(x);
  for(auto[x,y]:b.base)axis.insert(x);
  for(auto[x,y]:a.loop)axis.insert(x);
  for(auto[x,y]:b.loop)axis.insert(x);
  for(const Axis&p:axis){
    i8 x=get(a.base,p),y=get(b.base,p);
    bool X=get(a.loop,p),Y=get(b.loop,p);
    i8 z=0;
    if(!X&&!Y){if(x!=y)return 0;z=x;}
    else if(X&&!Y){if(y<x)return 0;z=y;}
    else if(!X&&Y){if(x<y)return 0;z=x;}
    else z=std::max(x,y);
    if(z)witness[p]=z;
  }
  return 1;
}

std::string show(const DV&a){
  if(a.empty())return "1";
  std::ostringstream os;bool first=1;
  for(auto[p,e]:a){
    if(!first)os<<"*";
    first=0;
    os<<p<<"^"<<e;
  }
  return os.str();
}
std::string show(const Cone&a){
  std::set<Axis>axis;
  for(auto[x,y]:a.base)axis.insert(x);
  for(auto[x,y]:a.loop)axis.insert(x);
  std::ostringstream os;bool first=1;
  for(const Axis&p:axis){
    i8 e=get(a.base,p);int k=get(a.loop,p);
    if(!e&&!k)continue;
    if(!first)os<<"*";
    first=0;
    os<<p<<"^";
    if(k)os<<"["<<e<<",∞)";
    else os<<e;
    if(k>1)os<<"{"<<k<<" loops}";
  }
  return first?"1":os.str();
}


//简单 Z 递归骨架检查
inline bool isPrime(i8 n){
  if(n<2)return 0;
  for(i8 p=2;p<=n/p;++p)if(n%p==0)return 0;
  return 1;
}

struct Shape{
  bool z_simple=1;//Z 坐标要求素数；带身份的素理想坐标允许素数幂范数
  bool only_rec=1;//有限退出抽象暂只处理递归树
  size_t trees=0;
  struct Rec{ i8 n=0,pos=0; };
  std::map<Axis,Rec>rec_pos;
  std::string why;
};

void scan(const Node&u,Shape&s);
void scan(const Tree&tree,Shape&s){
  ++s.trees;
  if(tree.axis==std::to_string(tree.n)&&!isPrime(tree.n)){
    s.z_simple=0;
    if(s.why.empty())s.why="首版 simple-Z 模式尚未归一化合数叉树 "+std::to_string(tree.n);
  }
  if(!tree.is_rec)s.only_rec=0;
  else{
    auto [it,ok]=s.rec_pos.emplace(tree.axis,Shape::Rec{tree.n,tree.pos});
    if(!ok&&(it->second.n!=tree.n||it->second.pos!=tree.pos)){
      s.only_rec=0;
      if(s.why.empty())s.why="同一棵树使用了不同递归分支";
    }
  }
  for(i8 i=0;i<tree.n;++i){
    if(tree.is_rec&&i==tree.pos)continue;
    scan(tree[i],s);
  }
}
void scan(const Forest&forest,Shape&s){
  for(const auto&[n,tree]:forest.son){(void)n;scan(*tree,s);}
}
void scan(const Node&u,Shape&s){
  if(auto p=std::get_if<Tp>(&u))scan(**p,s);
  else if(auto p=std::get_if<Fp>(&u))scan(**p,s);
}

using Exit=std::map<Axis,i8>;
bool eval(const Node&u,const Exit&exit,bool&supported);
bool eval(const Tree&tree,const Exit&exit,bool&supported){
  if(!tree.is_rec){supported=0;return 0;}
  auto it=exit.find(tree.axis);
  if(it==exit.end()||it->second==tree.pos){supported=0;return 0;}
  return eval(tree[it->second],exit,supported);
}
bool eval(const Forest&forest,const Exit&exit,bool&supported){
  for(const auto&[n,tree]:forest.son){
    (void)n;
    bool ok=1,value=eval(*tree,exit,ok);
    if(!ok){supported=0;return 0;}
    if(value)return 1;
  }
  return 0;
}
bool eval(const Node&u,const Exit&exit,bool&supported){
  if(std::holds_alternative<I0>(u))return 0;
  if(std::holds_alternative<I1>(u))return 1;
  if(auto p=std::get_if<Tp>(&u))return eval(**p,exit,supported);
  return eval(**std::get_if<Fp>(&u),exit,supported);
}

struct Dense{
  bool checked=0,ok=0;
  i8 total=0,covered=0;
  Exit hole;
  std::string why;
};

void enumerate(const Forest&forest,const std::vector<std::pair<Axis,Shape::Rec>>&axis,
  size_t k,Exit&now,Dense&ans){
  if(k==axis.size()){
    ++ans.total;bool supported=1;
    bool value=eval(forest,now,supported);
    if(!supported){ans.checked=0;ans.why="表达式超出有限退出抽象范围";return;}
    if(value)++ans.covered;
    else if(ans.hole.empty())ans.hole=now;
    return;
  }
  const auto&[id,info]=axis[k];
  for(i8 i=0;i<info.n;++i)if(i!=info.pos){
    now[id]=i;
    enumerate(forest,axis,k+1,now,ans);
    if(!ans.checked)return;
  }
  now.erase(id);
}

Dense denseAudit(const Forest&forest,const Shape&shape){
  Dense ans;
  if(!shape.z_simple||!shape.only_rec){
    ans.why=shape.why.empty()?"含普通有限树；首版尚未接入 MDD":shape.why;
    return ans;
  }
  i8 states=1;
  std::vector<std::pair<Axis,Shape::Rec>>axis(shape.rec_pos.begin(),shape.rec_pos.end());
  for(const auto&[id,info]:axis){
    (void)id;
    if(states>1000000/(info.n-1)){
      ans.why="有限退出状态超过首版上限 1000000";
      return ans;
    }
    states*=info.n-1;
  }
  ans.checked=1;
  Exit now;
  enumerate(forest,axis,0,now,ans);
  ans.ok=ans.checked&&ans.total==ans.covered;
  return ans;
}

struct Audit{
  Shape shape;
  std::vector<Cone>cones;
  bool distinct=1;
  size_t bad_a=0,bad_b=0;
  DV collision;
  Dense dense;
  inline bool legal()const{
    return shape.z_simple&&shape.only_rec&&distinct&&dense.checked&&dense.ok;
  }
};

Audit audit(const Forest&forest){
  Audit ans;
  scan(forest,ans.shape);
  collect(forest,Cone{},ans.cones);

  for(size_t i=0;i<ans.cones.size();++i){
    for(auto[p,k]:ans.cones[i].loop)if(k>1){
      ans.distinct=0;ans.bad_a=ans.bad_b=i;
      ans.collision=ans.cones[i].base;
      ++ans.collision[p];
      break;
    }
    if(!ans.distinct)break;
    for(size_t j=0;j<i;++j){
      DV witness;
      if(intersect(ans.cones[i],ans.cones[j],witness)){
        ans.distinct=0;ans.bad_a=j;ans.bad_b=i;ans.collision=std::move(witness);
        break;
      }
    }
    if(!ans.distinct)break;
  }
  ans.dense=denseAudit(forest,ans.shape);
  return ans;
}

std::string showExit(const Exit&a){
  std::ostringstream os;bool first=1;
  for(auto[p,i]:a){
    if(!first)os<<", ";
    first=0;
    os<<p<<" exits at "<<i;
  }
  return os.str();
}

void report(const Forest&forest,const Audit&a){
  std::cout<<"规范式: "<<forest<<"\n";
  std::cout<<"树节点: "<<a.shape.trees<<"，深度族: "<<a.cones.size()<<"\n";
  for(size_t i=0;i<a.cones.size();++i)
    std::cout<<"  ["<<i+1<<"] "<<show(a.cones[i])<<"    "<<a.cones[i].from<<"\n";

  if(a.distinct)std::cout<<"模互异: 通过（所有深度族两两不交）\n";
  else{
    std::cout<<"模互异: 失败，族 "<<a.bad_a+1<<" 与 "<<a.bad_b+1
      <<" 在 "<<show(a.collision)<<" 处碰撞\n";
  }

  if(a.dense.checked){
    std::cout<<"有限退出覆盖: "<<a.dense.covered<<"/"<<a.dense.total;
    if(!a.dense.ok)std::cout<<"，反例: "<<showExit(a.dense.hole);
    std::cout<<"\n";
  }else std::cout<<"有限退出覆盖: 未检查（"<<a.dense.why<<"）\n";

  if(a.legal()){
    std::cout<<"结论: LEGAL_RECURSIVE_SKELETON\n";
    std::cout<<"说明: 所有有限退出类型均覆盖；剩余情形必含无限递归尾。"
      <<"有限截断与收尾仍需另附证书。\n";
  }else std::cout<<"结论: REJECTED_OR_NOT_YET_SUPPORTED\n";
}
