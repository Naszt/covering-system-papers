#pragma once
/*
有限 Box 内核。

一个坐标是一棵满 p 叉树；Prefix 是从根开始的一串分支编号；
Box 是有限多个 Prefix 的笛卡尔积，未出现的坐标保持在根：

  axes: 2 5 5 9
  cover:
    box{1:[0,1], 3:[4]} + box{1:[1]}

裸 p 列表按位置生成坐标 1,2,...。也可以显式命名：

  axes: p2=2 p3=3 p5=5
  cover: box{p2:[0,1], p5:[4]}

这层故意不解释 p 是否来自素数、素理想范数或一般形式坐标。
朴素验证器会展开到输入中出现的最大深度；它只用于小例子和 MDD
的差分测试，因此有明确的 cell_limit，不承担大型构造的性能任务。
*/
#include<bits/stdc++.h>

namespace finite_box{

using Digit=unsigned long long;

/*
只实现 MDD 计数真正需要的任意精度自然数：加法、乘小整数和十进制输出。
完整覆盖直接归约成 1/1；普通小例子再用 uint64 gcd 约分，因此无需为了
一个计数类型引入 Boost/GMP，也不会改变现有“一条 g++ 命令即可编译”。
*/
class Big{
private:
  static constexpr uint32_t BASE=1000000000;
  __extension__ typedef unsigned __int128 Wide;
  std::vector<uint32_t>a;
  inline void clean(){while(a.size()>1&&!a.back())a.pop_back();}
public:
  Big(unsigned long long x=0){do{a.push_back(x%BASE);x/=BASE;}while(x);}
  Big&operator+=(const Big&b){
    a.resize(std::max(a.size(),b.a.size()),0);uint64_t carry=0;
    for(size_t i=0;i<a.size();++i){
      uint64_t x=(uint64_t)a[i]+(i<b.a.size()?b.a[i]:0)+carry;
      a[i]=x%BASE;carry=x/BASE;
    }
    if(carry)a.push_back(carry);
    return *this;
  }
  Big&operator*=(unsigned long long b){
    if(!b||isZero()){a.assign(1,0);return *this;}
    Wide carry=0;
    for(uint32_t&x:a){Wide z=(Wide)x*b+carry;x=z%BASE;carry=z/BASE;}
    while(carry){a.push_back(carry%BASE);carry/=BASE;}clean();return *this;
  }
  Big&operator-=(const Big&b){
    if(*this<b)throw std::runtime_error("[Big] 自然数减法出现负数");
    int64_t borrow=0;
    for(size_t i=0;i<a.size();++i){
      int64_t x=(int64_t)a[i]-(i<b.a.size()?b.a[i]:0)-borrow;
      if(x<0)x+=BASE,borrow=1;else borrow=0;a[i]=(uint32_t)x;
    }
    clean();return *this;
  }
  Big&operator/=(unsigned long long b){
    if(!b)throw std::runtime_error("[Big] 除数不能为 0");
    Wide remainder=0;
    for(size_t i=a.size();i-->0;){
      Wide value=remainder*BASE+a[i];a[i]=(uint32_t)(value/b);remainder=value%b;
    }
    clean();return *this;
  }
  inline bool isZero()const{return a.size()==1&&a[0]==0;}
  inline bool operator==(const Big&b)const{return a==b.a;}
  inline bool operator!=(const Big&b)const{return !(*this==b);}
  inline bool operator<(const Big&b)const{
    if(a.size()!=b.a.size())return a.size()<b.a.size();
    for(size_t i=a.size();i-->0;)if(a[i]!=b.a[i])return a[i]<b.a[i];
    return false;
  }
  std::optional<unsigned long long>toU64()const{
    unsigned long long ans=0;
    for(size_t i=a.size();i-->0;){
      if(ans>(std::numeric_limits<unsigned long long>::max()-a[i])/BASE)return std::nullopt;
      ans=ans*BASE+a[i];
    }
    return ans;
  }
  long double toLongDouble()const{
    long double answer=0;for(size_t i=a.size();i-->0;)answer=answer*BASE+a[i];return answer;
  }
  friend Big operator+(Big a,const Big&b){return a+=b;}
  friend Big operator-(Big a,const Big&b){return a-=b;}
  friend Big operator/(Big a,unsigned long long b){return a/=b;}
  friend std::ostream&operator<<(std::ostream&os,const Big&x){
    char fill=os.fill();os<<x.a.back();
    for(size_t i=x.a.size()-1;i-->0;)os<<std::setfill('0')<<std::setw(9)<<x.a[i];
    os.fill(fill);return os;
  }
};

struct Axis{
  std::string id;
  Digit arity=0;
};

struct Space{
  std::vector<Axis>axis;
  std::map<std::string,size_t>by_id;

  inline size_t find(const std::string&id)const{
    auto i=by_id.find(id);
    if(i==by_id.end())throw std::runtime_error("[Box] 未声明坐标: "+id);
    return i->second;
  }
};

struct Prefix{
  size_t axis=0;
  std::vector<Digit>digit;
};

struct Box{
  //prefix 始终按 axis 递增；空前缀不会保存。
  std::vector<Prefix>prefix;
  std::string label;
};

struct Cover{
  Space space;
  std::vector<Box>box;
  std::string source;
  std::optional<size_t>max_total_depth;
};

inline std::string trim(std::string s){
  auto blank=[](unsigned char c){return std::isspace(c);};
  while(!s.empty()&&blank(s.front()))s.erase(s.begin());
  while(!s.empty()&&blank(s.back()))s.pop_back();
  return s;
}

inline std::string withoutComments(const std::string&source){
  std::istringstream in(source);std::ostringstream out;std::string line;
  while(std::getline(in,line)){
    size_t p=line.find('#');if(p!=std::string::npos)line.resize(p);
    out<<line<<'\n';
  }
  return out.str();
}

inline Digit readUnsigned(const std::string&s,const std::string&where){
  if(s.empty()||!std::all_of(s.begin(),s.end(),[](unsigned char c){return std::isdigit(c);}))
    throw std::runtime_error("[Box] "+where+" 需要非负整数: "+s);
  Digit ans=0;
  for(char c:s){
    Digit x=c-'0';
    if(ans>(std::numeric_limits<Digit>::max()-x)/10)
      throw std::runtime_error("[Box] 整数溢出: "+s);
    ans=ans*10+x;
  }
  return ans;
}

inline Space parseAxes(std::string text){
  for(char&c:text)if(c==','||c==';'||c=='\n'||c=='\r'||c=='\t')c=' ';
  std::istringstream in(text);std::string token;Space ans;size_t position=0;
  while(in>>token){
    std::string id,value;size_t equal=token.find('=');
    if(equal==std::string::npos)id=std::to_string(++position),value=token;
    else{
      id=trim(token.substr(0,equal));value=trim(token.substr(equal+1));
      if(id.empty())throw std::runtime_error("[Box] 坐标名不能为空");
    }
    Digit p=readUnsigned(value,"分叉数");
    if(p<2)throw std::runtime_error("[Box] 坐标 "+id+" 的分叉数必须 >= 2");
    if(p>1000000)throw std::runtime_error("[Box] 坐标 "+id+" 的分叉数超过当前上限 1000000");
    if(ans.by_id.count(id))throw std::runtime_error("[Box] 重复坐标名: "+id);
    ans.by_id[id]=ans.axis.size();ans.axis.push_back({id,p});
  }
  if(ans.axis.empty())throw std::runtime_error("[Box] axes 至少声明一个坐标");
  return ans;
}

class Parser{
private:
  std::string a;size_t pos=0;Space space;

  inline void skip(){while(pos<a.size()&&std::isspace((unsigned char)a[pos]))++pos;}
  inline bool match(char c){skip();if(pos<a.size()&&a[pos]==c){++pos;return 1;}return 0;}
  inline bool word(const std::string&s){
    skip();if(a.compare(pos,s.size(),s))return 0;
    size_t e=pos+s.size();
    if(e<a.size()&&(std::isalnum((unsigned char)a[e])||a[e]=='_'))return 0;
    pos=e;return 1;
  }
  inline std::string until(char c){
    skip();size_t begin=pos;
    while(pos<a.size()&&a[pos]!=c)++pos;
    if(pos==a.size())throw std::runtime_error(std::string("[Box] 缺少 '")+c+"'");
    return trim(a.substr(begin,pos-begin));
  }
  inline Digit number(){
    skip();size_t begin=pos;
    while(pos<a.size()&&std::isdigit((unsigned char)a[pos]))++pos;
    return readUnsigned(a.substr(begin,pos-begin),"分支编号");
  }

  Box readBox(){
    if(!word("box"))throw std::runtime_error("[Box] 需要 box{...}");
    if(!match('{'))throw std::runtime_error("[Box] box 后缺少 '{'");
    Box ans;std::set<size_t>used;
    skip();if(match('}'))return ans;//box{} 是全集
    while(1){
      std::string id=until(':');++pos;size_t axis=space.find(id);
      if(!used.insert(axis).second)throw std::runtime_error("[Box] 同一 Box 重复坐标: "+id);
      if(!match('['))throw std::runtime_error("[Box] 前缀需要使用 [...]");
      Prefix prefix;prefix.axis=axis;
      skip();
      if(!match(']')){
        while(1){
          Digit x=number();
          if(x>=space.axis[axis].arity)
            throw std::runtime_error("[Box] 坐标 "+id+" 的分支 "+std::to_string(x)+" 越界");
          prefix.digit.push_back(x);
          if(match(']'))break;
          if(!match(','))throw std::runtime_error("[Box] 前缀分支之间需要 ','");
        }
      }
      if(!prefix.digit.empty())ans.prefix.push_back(std::move(prefix));
      if(match('}'))break;
      if(!match(','))throw std::runtime_error("[Box] 坐标前缀之间需要 ','");
    }
    std::sort(ans.prefix.begin(),ans.prefix.end(),[](const Prefix&a,const Prefix&b){return a.axis<b.axis;});
    return ans;
  }

public:
  Parser(std::string body,Space s):a(std::move(body)),space(std::move(s)){}

  Cover parse(const std::string&source){
    Cover ans;ans.space=space;ans.source=source;
    skip();
    while(pos<a.size()){
      ans.box.push_back(readBox());skip();
      if(pos==a.size())break;
      if(!match('+'))throw std::runtime_error("[Box] Box 之间需要 '+'");
    }
    if(ans.box.empty())throw std::runtime_error("[Box] cover 至少需要一个 Box");
    return ans;
  }
};

inline Cover parse(const std::string&source){
  std::string a=withoutComments(source);size_t axes=a.find("axes:");
  if(axes==std::string::npos)throw std::runtime_error("[Box] 缺少 axes:");
  size_t cover=a.find("cover:",axes+5);
  if(cover==std::string::npos)throw std::runtime_error("[Box] 缺少 cover:");
  std::string header=a.substr(axes+5,cover-(axes+5)),axis_text,line;std::optional<size_t>bound;
  std::istringstream lines(header);
  while(std::getline(lines,line)){
    line=trim(line);
    if(line.rfind("max_total_depth:",0)==0){
      auto value=readUnsigned(trim(line.substr(16)),"max_total_depth");
      if(value>std::numeric_limits<size_t>::max())throw std::runtime_error("[Box] max_total_depth 溢出");
      bound=(size_t)value;
    }else axis_text+=line+' ';
  }
  Space space=parseAxes(axis_text);
  Parser parser(a.substr(cover+6),std::move(space));auto ans=parser.parse(source);ans.max_total_depth=bound;return ans;
}

inline const Prefix*find(const Box&box,size_t axis){
  auto i=std::lower_bound(box.prefix.begin(),box.prefix.end(),axis,
    [](const Prefix&a,size_t b){return a.axis<b;});
  return i!=box.prefix.end()&&i->axis==axis?&*i:nullptr;
}

inline bool startsWith(const std::vector<Digit>&a,const std::vector<Digit>&prefix){
  return a.size()>=prefix.size()&&std::equal(prefix.begin(),prefix.end(),a.begin());
}

//a 包含 b，当且仅当 a 在每个坐标上的限制都是 b 的前缀。
inline bool contains(const Box&a,const Box&b){
  for(const Prefix&x:a.prefix){
    const Prefix*y=find(b,x.axis);
    if(!y||!startsWith(y->digit,x.digit))return 0;
  }
  return 1;
}

inline bool compatible(const std::vector<Digit>&a,const std::vector<Digit>&b){
  size_t n=std::min(a.size(),b.size());return std::equal(a.begin(),a.begin()+n,b.begin());
}

inline std::optional<Box>intersection(const Box&a,const Box&b){
  Box ans;size_t i=0,j=0;
  while(i<a.prefix.size()||j<b.prefix.size()){
    if(j==b.prefix.size()||(i<a.prefix.size()&&a.prefix[i].axis<b.prefix[j].axis))
      ans.prefix.push_back(a.prefix[i++]);
    else if(i==a.prefix.size()||b.prefix[j].axis<a.prefix[i].axis)
      ans.prefix.push_back(b.prefix[j++]);
    else{
      const Prefix&x=a.prefix[i++],&y=b.prefix[j++];
      if(!compatible(x.digit,y.digit))return std::nullopt;
      ans.prefix.push_back(x.digit.size()>=y.digit.size()?x:y);
    }
  }
  return ans;
}

inline bool disjoint(const Box&a,const Box&b){return !intersection(a,b).has_value();}

inline std::vector<size_t>depthVector(const Box&box,size_t n){
  std::vector<size_t>ans(n);
  for(const Prefix&p:box.prefix)ans[p.axis]=p.digit.size();
  return ans;
}

inline std::string show(const Space&space,const Box&box){
  std::ostringstream os;os<<"box{";
  for(size_t i=0;i<box.prefix.size();++i){
    if(i)os<<", ";
    const Prefix&p=box.prefix[i];os<<space.axis[p.axis].id<<":[";
    for(size_t j=0;j<p.digit.size();++j){if(j)os<<',';os<<p.digit[j];}
    os<<']';
  }
  return os<<'}',os.str();
}

inline std::string showDepth(const Space&space,const std::vector<size_t>&depth){
  std::ostringstream os;os<<'(';
  for(size_t i=0;i<depth.size();++i){if(i)os<<", ";os<<space.axis[i].id<<':'<<depth[i];}
  return os<<')',os.str();
}

inline bool containsPoint(const Box&box,const std::vector<std::vector<Digit>>&point){
  for(const Prefix&p:box.prefix)if(!startsWith(point[p.axis],p.digit))return 0;
  return 1;
}

inline bool entirelyUncovered(const Cover&cover,const Box&candidate){
  return std::all_of(cover.box.begin(),cover.box.end(),[&](const Box&box){return disjoint(box,candidate);});
}

/*
从一个未覆盖公共细分点出发，逐坐标删除最深限制；只要放大后的 Box 仍与
所有已覆盖 Box 不交就保留删除。结果依赖坐标顺序，但一定是包含该点且无法
再沿任一坐标向父节点放大的符号空缺，比只打印完整网格点更适合继续构造。
*/
inline Box maximalHole(const Cover&cover,const std::vector<std::vector<Digit>>&point){
  Box ans;
  for(size_t axis=0;axis<point.size();++axis)if(!point[axis].empty())ans.prefix.push_back({axis,point[axis]});
  bool changed=1;
  while(changed){
    changed=0;
    for(size_t axis=0;axis<cover.space.axis.size();++axis){
      const Prefix*p=find(ans,axis);if(!p)continue;Box next=ans;
      auto i=std::lower_bound(next.prefix.begin(),next.prefix.end(),axis,
        [](const Prefix&a,size_t b){return a.axis<b;});
      i->digit.pop_back();if(i->digit.empty())next.prefix.erase(i);
      if(entirelyUncovered(cover,next)){ans=std::move(next);changed=1;}
    }
  }
  return ans;
}

struct ReferenceAudit{
  bool checked=0,full=0,disjoint_cover=1,depth_unique=1,depth_bound_ok=1;
  unsigned long long cells=0,covered=0,cell_limit=0;
  size_t overlap_a=0,overlap_b=0,depth_a=0,depth_b=0;
  std::optional<Box>overlap;
  std::vector<size_t>max_depth;
  size_t largest_total_depth=0;
  std::vector<std::vector<Digit>>hole;
  std::string measure,why;
};

inline void enumerate(const Cover&cover,const std::vector<size_t>&depth,size_t axis,size_t level,
  std::vector<std::vector<Digit>>&point,ReferenceAudit&ans){
  if(axis==cover.space.axis.size()){
    bool hit=0;for(const Box&box:cover.box)if(containsPoint(box,point)){hit=1;break;}
    if(hit)++ans.covered;else if(ans.hole.empty())ans.hole=point;
    return;
  }
  if(level==depth[axis]){enumerate(cover,depth,axis+1,0,point,ans);return;}
  for(Digit x=0;x<cover.space.axis[axis].arity;++x){
    point[axis][level]=x;enumerate(cover,depth,axis,level+1,point,ans);
  }
}

inline ReferenceAudit referenceAudit(const Cover&cover,unsigned long long cell_limit=1000000){
  ReferenceAudit ans;ans.cell_limit=cell_limit;ans.max_depth.assign(cover.space.axis.size(),0);
  std::map<std::vector<size_t>,size_t>seen;
  for(size_t i=0;i<cover.box.size();++i){
    auto depth=depthVector(cover.box[i],cover.space.axis.size());
    size_t total=std::accumulate(depth.begin(),depth.end(),(size_t)0);
    ans.largest_total_depth=std::max(ans.largest_total_depth,total);
    if(cover.max_total_depth&&total>*cover.max_total_depth)ans.depth_bound_ok=0;
    for(size_t j=0;j<depth.size();++j)ans.max_depth[j]=std::max(ans.max_depth[j],depth[j]);
    auto [where,fresh]=seen.emplace(depth,i);
    if(!fresh&&ans.depth_unique)ans.depth_unique=0,ans.depth_a=where->second,ans.depth_b=i;
    for(size_t j=0;j<i;++j)if(!disjoint(cover.box[j],cover.box[i])&&ans.disjoint_cover){
      ans.disjoint_cover=0;ans.overlap_a=j;ans.overlap_b=i;ans.overlap=intersection(cover.box[j],cover.box[i]);
    }
  }

  unsigned long long cells=1;
  for(size_t i=0;i<ans.max_depth.size();++i)
    for(size_t d=0;d<ans.max_depth[i];++d){
      Digit p=cover.space.axis[i].arity;
      if(cells>cell_limit/p){ans.why="公共细分超过朴素验证上限 "+std::to_string(cell_limit);return ans;}
      cells*=p;
    }
  ans.checked=1;ans.cells=cells;
  std::vector<std::vector<Digit>>point(ans.max_depth.size());
  for(size_t i=0;i<point.size();++i)point[i].resize(ans.max_depth[i]);
  enumerate(cover,ans.max_depth,0,0,point,ans);ans.full=ans.covered==ans.cells;
  unsigned long long g=std::gcd(ans.covered,ans.cells);
  ans.measure=std::to_string(ans.covered/g)+"/"+std::to_string(ans.cells/g);
  return ans;
}

inline std::string showPoint(const Space&space,const std::vector<std::vector<Digit>>&point){
  std::ostringstream os;os<<'{';bool first=1;
  for(size_t i=0;i<point.size();++i)if(!point[i].empty()){
    if(!first)os<<", ";
    first=0;os<<space.axis[i].id<<":[";
    for(size_t j=0;j<point[i].size();++j){if(j)os<<',';os<<point[i][j];}
    os<<']';
  }
  return os<<'}',os.str();
}

inline void report(const Cover&cover,const ReferenceAudit&a){
  std::cout<<"坐标: ";
  for(size_t i=0;i<cover.space.axis.size();++i){if(i)std::cout<<", ";std::cout<<cover.space.axis[i].id<<'='<<cover.space.axis[i].arity;}
  std::cout<<"\nBox 数: "<<cover.box.size()<<"\n";
  for(size_t i=0;i<cover.box.size();++i){
    auto depth=depthVector(cover.box[i],cover.space.axis.size());
    std::cout<<"  ["<<i+1<<"] "<<show(cover.space,cover.box[i])<<"  depth="
      <<showDepth(cover.space,depth)<<"  total="<<std::accumulate(depth.begin(),depth.end(),(size_t)0)<<"\n";
  }
  std::cout<<"深度向量互异: "<<(a.depth_unique?"通过":"失败");
  if(!a.depth_unique)std::cout<<"（Box "<<a.depth_a+1<<" 与 "<<a.depth_b+1<<"）";
  std::cout<<"\n两两不交: "<<(a.disjoint_cover?"通过":"失败");
  if(!a.disjoint_cover)std::cout<<"（Box "<<a.overlap_a+1<<" 与 "<<a.overlap_b+1
    <<"，交="<<show(cover.space,*a.overlap)<<"）";
  std::cout<<'\n';
  std::cout<<"最大总深度: "<<a.largest_total_depth;
  if(cover.max_total_depth)std::cout<<" / 限制 "<<*cover.max_total_depth<<"（"<<(a.depth_bound_ok?"通过":"失败")<<"）";
  std::cout<<'\n';
  if(!a.checked){std::cout<<"朴素精确验证: 未运行（"<<a.why<<"）\n";return;}
  std::cout<<"朴素精确验证: "<<a.covered<<'/'<<a.cells<<"，测度="<<a.measure<<"\n";
  if(!a.full)std::cout<<"未覆盖点: "<<showPoint(cover.space,a.hole)<<"\n";
  if(!a.full)std::cout<<"极大空缺 Box: "<<show(cover.space,maximalHole(cover,a.hole))<<"\n";
  std::cout<<"结论: "<<(a.full?"FULL":"NOT_FULL")<<"\n";
}

}//namespace finite_box
