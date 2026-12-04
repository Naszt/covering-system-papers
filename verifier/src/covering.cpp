/*
Covering System 形式化验证工具。

入口只保留通用验证：表达式、plus/sub、整环与自由树前端，以及 40/42/43/44
共享的构造证书流程。搜索可以复杂，但不能进入最终验证器的信任边界。
*/
#include"covering.hpp"
#include"recursive_script.hpp"
#include"construction_frontend.hpp"
#include"explicit_branches.hpp"
#include"paper40_branches.hpp"
#include"rings.hpp"
#include"free_product.hpp"
#include"finite_box.hpp"
#include"prefix_mdd.hpp"
#include"box_frontends.hpp"
#include"macro_proof.hpp"
#include"certificate.hpp"
#include"lean_export.hpp"
#include"suggest.hpp"
#ifdef _WIN32
#include<conio.h>
#include<windows.h>
#include<shellapi.h>
#endif

namespace fs=std::filesystem;
using Clock=std::chrono::steady_clock;

const std::string BASELINE=
  "5↑(1,2↑,3↑,0)+7↑(1,2↑,3↑,5_3↑,5_3↑2↑,5_3↑3↑)";
const std::string CLASSIC="2(1,2_0)+3(1,2_1,2_{11})";
fs::path executable_dir=".";

fs::path executablePath(const char*argv0){
#ifdef _WIN32
  std::wstring path(32768,L'\0');
  DWORD size=GetModuleFileNameW(nullptr,path.data(),(DWORD)path.size());
  if(size&&size<path.size()){path.resize(size);return fs::path(path);}
#endif
  return fs::absolute(argv0);
}

fs::path argumentPath(int index,char**argv){
#ifdef _WIN32
  int count=0;auto wide=CommandLineToArgvW(GetCommandLineW(),&count);
  if(!wide||index>=count){if(wide)LocalFree(wide);
    throw std::runtime_error("无法读取文件路径参数");}
  fs::path result(wide[index]);LocalFree(wide);return result;
#else
  return fs::path(argv[index]);
#endif
}

double seconds(Clock::time_point begin){
  return std::chrono::duration<double>(Clock::now()-begin).count();
}

class ParallelTeam{
  std::mutex mutex_;std::condition_variable wake_,done_;bool stop_=false;
  size_t generation_=0,finished_=0,jobs_=0;std::atomic<size_t>next_=0;
  std::function<void(size_t)>task_;std::vector<std::thread>worker_;
  void loop(){size_t seen=0;for(;;){std::unique_lock lock(mutex_);
      wake_.wait(lock,[&]{return stop_||generation_!=seen;});if(stop_)return;
      seen=generation_;lock.unlock();while(1){size_t job=next_++;
        if(job>=jobs_)break;
        task_(job);}
      lock.lock();if(++finished_==worker_.size())done_.notify_one();}}
public:
  ParallelTeam(){size_t count=std::max<size_t>(1,std::thread::hardware_concurrency());
    worker_.reserve(count);for(size_t i=0;i<count;++i)worker_.emplace_back([this]{loop();});}
  ~ParallelTeam(){{std::lock_guard lock(mutex_);stop_=true;++generation_;}
    wake_.notify_all();for(auto&t:worker_)t.join();}
  void run(size_t jobs,const std::function<void(size_t)>&task){
    if(!jobs)return;
    {std::lock_guard lock(mutex_);jobs_=jobs;task_=task;next_=0;
      finished_=0;++generation_;}
    wake_.notify_all();std::unique_lock lock(mutex_);
    done_.wait(lock,[&]{return finished_==worker_.size();});
  }
};

ParallelTeam&parallelTeam(){static ParallelTeam team;return team;}

std::string readFile(const fs::path&path){
  std::ifstream in(path,std::ios::binary);
  if(!in)throw std::runtime_error("无法打开文件: "+path.string());
  return {std::istreambuf_iterator<char>(in),{}};
}

std::string readExample(const std::string&name){
  auto path=executable_dir/".."/"examples"/name;
  if(fs::exists(path))return readFile(path);
  throw std::runtime_error("找不到内置样例: "+name);
}

std::string withoutCover(std::string source){
  size_t at=source.rfind("\ncover =");
  if(at==std::string::npos)at=source.rfind("\ncover=");
  if(at==std::string::npos)throw std::runtime_error("公共输入库缺少 cover");
  source.resize(at);return source;
}

std::string constructionSource(unsigned id){
  if(id==40)return readExample("40.nrec");
  if(id==42)return withoutCover(readExample("40.nrec"))+'\n'+readExample("42.nrec");
  if(id==43)return readExample("43.nrec");
  if(id==44)return withoutCover(readExample("40.nrec"))+'\n'
    +withoutCover(readExample("42.nrec"))+'\n'+readExample("44.nrec");
  throw std::runtime_error("只内置 40、42、43、44");
}

fs::path representativePath(unsigned id){
  return executable_dir/".."/"examples"/(std::to_string(id)+".nrep");
}

size_t loadRepresentativeCheckpoint(unsigned id,
  const std::vector<construction_frontend::Ptr>&part,
  std::vector<construction_frontend::BranchPlacement>&placement,
  std::vector<std::vector<regular_lattice::PadicPoint>>*history=nullptr,
  std::vector<regular_lattice::PadicPoint>*cylinder_history=nullptr,
  bool compatible_prefix=false){
  auto path=representativePath(id);if(!fs::exists(path))return 0;
  std::ifstream in(path);std::string magic;unsigned stored_id=0;size_t stored_blocks=0;
  if(!(in>>magic>>stored_id>>stored_blocks)||(magic!="NREP1"&&magic!="NREP2")||stored_id!=id||
      (!compatible_prefix&&stored_blocks!=part.size()))
    throw std::runtime_error("代表元检查点头部不匹配");
  std::vector<std::vector<const construction_frontend::Term*>>variable(part.size());
  for(size_t i=0;i<part.size();++i)variable[i]=
    construction_frontend::placementVariables(part[i]);
  size_t loaded=0,block=0,index=0,count=0;
  //最后一个槽留给全局覆盖 CEGIS；前面的槽仍逐块保存上下文反例。
  if(history)history->resize(part.size()+1);
  auto readPlacement=[&]{if(!(in>>block>>index>>count))
      throw std::runtime_error("代表元检查点记录损坏");
    std::vector<i8>digit(count);for(auto&x:digit){unsigned long long value=0;
      if(!(in>>value)||value>127)throw std::runtime_error("代表元检查点数码损坏");
      x=(i8)value;}
    if(block>=part.size()||index>=variable[block].size()){
      if(compatible_prefix)return false;
      throw std::runtime_error("代表元检查点变量编号越界");}
    const auto*u=variable[block][index];auto expected=construction_frontend::defaultPlacement(u);
    if(count!=expected.size()){
      if(compatible_prefix)return false;
      throw std::runtime_error("代表元检查点数码长度不匹配");}
    placement[block][u]=std::move(digit);++loaded;return true;};
  if(magic=="NREP1")while(in.peek()!=EOF){in>>std::ws;if(in.peek()==EOF)break;
      if(!readPlacement())break;}
  else{std::string kind;while(in>>kind){
      if(kind=="R"){if(!readPlacement())break;continue;}
      if(kind!="W"&&kind!="C")throw std::runtime_error("代表元检查点记录类型损坏");
      size_t axes=0;unsigned random_tail=0;uint64_t seed=0;
      if(!(in>>block>>random_tail>>seed>>axes)||block>part.size()||random_tail>1)
        throw std::runtime_error("代表元检查点反例头部损坏");
      regular_lattice::PadicPoint point;point.random_tail=random_tail;point.seed=seed;
      for(size_t i=0;i<axes;++i){unsigned axis=0,length=0;
        if(!(in>>axis>>length)||axis>127)throw std::runtime_error("代表元检查点反例坐标损坏");
        std::vector<i8>word(length);for(auto&x:word){unsigned value=0;
          if(!(in>>value)||value>=axis)throw std::runtime_error("代表元检查点反例数码损坏");
          x=(i8)value;}
        point.prefix.push_back({(i8)axis,std::move(word)});}
      if(kind=="W"&&history)(*history)[block].push_back(std::move(point));
      if(kind=="C"&&cylinder_history)cylinder_history->push_back(std::move(point));
    }
  }
  return loaded;
}

void saveRepresentativeCheckpoint(unsigned id,
  const std::vector<construction_frontend::Ptr>&part,
  const std::vector<construction_frontend::BranchPlacement>&placement,
  const std::vector<std::vector<regular_lattice::PadicPoint>>*history=nullptr,
  const std::vector<regular_lattice::PadicPoint>*cylinder_history=nullptr){
  auto path=representativePath(id),temporary=path;temporary+="."+
    std::to_string(Clock::now().time_since_epoch().count())+".tmp";
  std::ofstream out(temporary,std::ios::trunc);if(!out)
    throw std::runtime_error("无法写入代表元检查点");
  out<<(history||cylinder_history?"NREP2 ":"NREP1 ")<<id<<' '<<part.size()<<'\n';
  for(size_t block=0;block<part.size();++block){auto variable=
      construction_frontend::placementVariables(part[block]);
    for(size_t index=0;index<variable.size();++index){auto at=
        placement[block].find(variable[index]);if(at==placement[block].end())continue;
      if(history||cylinder_history)out<<"R ";
      out<<block<<' '<<index<<' '<<at->second.size();
      for(i8 digit:at->second)out<<' '<<(unsigned)digit;
      out<<'\n';}}
  if(history)for(size_t block=0;block<history->size();++block)
    for(const auto&point:(*history)[block]){out<<"W "<<block<<' '
        <<point.random_tail<<' '<<point.seed<<' '<<point.prefix.size();
      for(const auto&[axis,word]:point.prefix){out<<' '<<(unsigned)axis<<' '<<word.size();
        for(i8 digit:word)out<<' '<<(unsigned)digit;}
      out<<'\n';}
  if(cylinder_history)for(const auto&point:*cylinder_history){out<<"C "<<part.size()<<' '
      <<point.random_tail<<' '<<point.seed<<' '<<point.prefix.size();
    for(const auto&[axis,word]:point.prefix){out<<' '<<(unsigned)axis<<' '<<word.size();
      for(i8 digit:word)out<<' '<<(unsigned)digit;}
    out<<'\n';}
  out.close();if(!out)throw std::runtime_error("代表元检查点写入失败");
#ifdef _WIN32
  if(!MoveFileExW(temporary.c_str(),path.c_str(),
      MOVEFILE_REPLACE_EXISTING|MOVEFILE_WRITE_THROUGH))
    throw std::runtime_error("代表元检查点原子替换失败");
#else
  fs::rename(temporary,path);
#endif
}

int verifyExpression(const std::string&source){
  if(rings::recognizes(source)){
    auto parsed=rings::parse(source);rings::report(parsed);
    auto cover=box_frontends::fromRing(parsed);auto reference=finite_box::referenceAudit(cover);
    prefix_mdd::Manager manager(prefix_mdd::schema(cover));auto proof=prefix_mdd::prove(manager,cover);
    std::cout<<"\n深度向量互异: "<<(reference.depth_unique?"通过":"失败")<<'\n';
    prefix_mdd::report(cover,manager,proof);
    bool legal=proof.full&&reference.depth_unique&&reference.depth_bound_ok;
    std::cout<<"整环构造: "<<(legal?"LEGAL_RING_COVER":"REJECTED_RING_COVER")<<'\n';
    return legal?0:2;
  }
  recursive_script::Script script;auto forest=recursive_script::parse(source,&script);
  auto result=audit(*forest);report(*forest,result);
  if(!script.complete()){
    std::cout<<"未消去假设:";for(const auto&name:script.assumption)std::cout<<' '<<name;
    std::cout<<"\n结论: INCOMPLETE_RECURSIVE_PROOF\n";
  }
  return result.legal()&&script.complete()?0:2;
}

int proveExpression(const std::string&source){
  recursive_script::Script script;auto forest=recursive_script::parse(source,&script);
  Proof add_proof;Node covered=plus(*forest,&add_proof);
  std::cout<<"输入: "<<*forest<<"\n\n=== plus：累计覆盖 ===\n";report(add_proof);
  std::cout<<"结论: U="<<covered<<"\n\n=== sub：维护空缺 ===\n";
  bool empty=false;
  try{Proof sub_proof;Node remain=sub(*forest,&sub_proof);report(sub_proof);
    std::cout<<"结论: R="<<remain<<'\n';empty=std::holds_alternative<I0>(remain);}
  catch(const std::exception&e){std::cout<<"未执行: "<<e.what()<<'\n';}
  return std::holds_alternative<I1>(covered)&&empty&&script.complete()?0:2;
}

int verifyFree(const std::string&source){
  auto space=free_product::parse(source);free_product::report(space);
  auto cover=box_frontends::freeUniverse(space);
  prefix_mdd::Manager manager(prefix_mdd::schema(cover));auto proof=prefix_mdd::prove(manager,cover);
  std::cout<<"Box IR: "<<cover.space.axis.size()<<" 条坐标，全集根 #"<<proof.root
    <<"，证书="<<proof.root_hash<<'\n';return 0;
}

int verifyFiniteBox(const std::string&source,bool suggest=false){
  auto cover=finite_box::parse(source);auto reference=finite_box::referenceAudit(cover);
  finite_box::report(cover,reference);prefix_mdd::Manager manager(prefix_mdd::schema(cover));
  auto proof=prefix_mdd::prove(manager,cover);prefix_mdd::report(cover,manager,proof);
  if(suggest)suggestions::report(cover,suggestions::suggest(cover));
  bool legal=proof.full&&reference.depth_unique&&reference.depth_bound_ok;
  std::cout<<"有限构造: "<<(legal?"LEGAL_FINITE_COVER":"REJECTED_FINITE_COVER")<<'\n';
  return legal?0:2;
}

int verifyMacro(unsigned id){
  auto construction=macro_proof::parse(readExample(std::to_string(id)+".cproof"));
  auto audit=macro_proof::audit(construction);macro_proof::report(construction,audit);
  return audit.ok()?0:2;
}

//调试代表元时不必先重放深度支撑。这个入口只重放同一套严格
//prior-context 公式；它不是较弱的验证器，也不会改变最终结论标签。
int verifyExact(unsigned id){
  auto begin=Clock::now();construction_frontend::Document document(constructionSource(id));
  auto root=document.parse();auto labels=document.coverLabels();
  std::cout<<id<<" 构造：重放具名 x / 裸 x=1 充分义务\n";
  auto exact=construction_frontend::auditExactCover(root,labels,[](const auto&row){
    std::cout<<"  "<<row.index<<". "<<row.label<<" x="<<row.x_occurrences
      <<" unmet-root="<<(row.obligation_checked?"#"+std::to_string(row.unmet):"-")
      <<" nodes="<<row.nodes<<'\n'<<std::flush;});
  bool ok=exact.obligations&&exact.full&&exact.sub_supported;
  std::cout<<"用时="<<seconds(begin)<<" s，结论: "
    <<(ok?"EXACT_REPRESENTATIVES_VERIFIED":"REPRESENTATIVES_PENDING")<<'\n';
  if(exact.failed_part)std::cout<<"首个未解除项: "<<exact.failed_part<<"\n";
  if(!exact.why.empty())std::cout<<"原因: "<<exact.why<<'\n';
  return ok?0:3;
}

int verifyExactSub(unsigned id){
  auto begin=Clock::now();construction_frontend::Document document(constructionSource(id));
  auto root=document.parse();auto labels=document.coverLabels();
  std::cout<<id<<" 构造：旧式 sub 导航（不同根坐标的差不作为最终证明）\n";
  auto audit=construction_frontend::auditExactSub(root,labels,[](const auto&row){
    std::cout<<"  "<<row.index<<". "<<row.label<<" remainder=#"<<row.remainder
      <<" mass<="<<std::setprecision(8)<<(double)row.remainder_mass_upper
      <<" nodes="<<row.nodes<<'\n'<<std::flush;},5000000);
  std::cout<<"用时="<<seconds(begin)<<" s，结论: ";
  if(audit.full)std::cout<<"EXACT_REPRESENTATIVES_VERIFIED\n";
  else if(audit.limit_reached)std::cout<<"SEARCH_LIMIT_REACHED（停在第 "
    <<audit.stopped_part<<" 项）\n";
  else std::cout<<"ABSOLUTE_REMAINDER_NONEMPTY\n";
  if(!audit.full&&!audit.limit_reached){auto frontier=
      construction_frontend::latticeFrontier(audit.manager,audit.remainder,6);
    std::cout<<"空缺可达节点="<<frontier.reachable_nodes<<"，坐标=";
    for(const auto&[axis,n]:frontier.axis_nodes)std::cout<<axis<<':'<<n<<' ';
    std::cout<<"\n前 "<<frontier.box.size()<<" 个小坐标投影（p<=7）：\n";
    for(const auto&box:frontier.box)std::cout<<"  "<<box<<'\n';}
  if(!audit.why.empty())std::cout<<"原因: "<<audit.why<<'\n';
  return audit.full?0:3;
}

std::string showPoint(const regular_lattice::PadicPoint&point,size_t limit=SIZE_MAX){
  auto prefix=point.prefix;std::sort(prefix.begin(),prefix.end());std::string answer;
  size_t shown=0;for(const auto&[q,word]:prefix){if(shown++>=limit){answer+=" · ...";break;}
    if(!answer.empty())answer+=" · ";
    answer+=std::to_string(q)+"_{";for(size_t i=0;i<word.size();++i){
      if(i)answer+=',';
      answer+=std::to_string(word[i]);}answer+='}';}
  return answer.empty()?"未约束点":answer;
}

std::string termPath(const construction_frontend::Ptr&root,
  const construction_frontend::Term*target){
  using construction_frontend::Kind;std::string answer;
  std::function<bool(const construction_frontend::Ptr&,std::string)>walk=
    [&](const auto&u,std::string path){if(u.get()==target){answer=std::move(path);return true;}
      for(size_t i=0;i<u->child.size();++i){std::string next=path;
        if(u->kind==Kind::Split||u->kind==Kind::Arrow)
          next+=(next.empty()?"":"/")+std::to_string((unsigned)u->prime)+"["+
            std::to_string(i)+"]";
        else if(u->kind==Kind::Sum)next+=std::string(next.empty()?"":"/")+"+["+
          std::to_string(i)+"]";
        else if(u->kind==Kind::Product)next+=std::string(next.empty()?"":"/")+"·["+
          std::to_string(i)+"]";
        else if(u->kind==Kind::Covered)next+=std::string(next.empty()?"":"/")+"x";
        if(walk(u->child[i],std::move(next)))return true;}
      return false;};
  walk(root,"");return answer;
}

int verifyExactCoverage(unsigned id,size_t state_limit=2000000){
  auto begin=Clock::now();construction_frontend::Document document(constructionSource(id));
  auto root=document.parse();std::vector<construction_frontend::Ptr>part=
    root->kind==construction_frontend::Kind::Sum?root->child:
      std::vector<construction_frontend::Ptr>{root};
  //检查点按“出现位置”保存变量；验收时也必须展开共享 DAG，才能逐项
  //恢复同一子式在不同祖先位置所选的不同代表元。
  for(auto&u:part)u=construction_frontend::copy(u);
  std::vector<construction_frontend::BranchPlacement>placement(part.size());
  size_t resumed=loadRepresentativeCheckpoint(id,part,placement);
  regular_lattice::Manager manager;
  std::vector<regular_lattice::Id>term;term.reserve(part.size());
  for(size_t i=0;i<part.size();++i){construction_frontend::LatticeMemo memo;
    term.push_back(construction_frontend::latticeMemo(part[i],manager,
      construction_frontend::LatticeView::Contribution,memo,&placement[i]));}
  std::cout<<id<<" 构造：重放 "<<resumed
    <<" 个代表元变量；余因子共归纳全集判定，初始节点="
    <<manager.nodes()<<'\n'<<std::flush;
  regular_lattice::CoverageSolver solver(manager,state_limit);auto audit=solver.audit(term);
  std::cout<<"states="<<audit.states<<" cofactors="<<audit.cofactors
    <<" nodes="<<manager.nodes()<<" time="<<seconds(begin)<<" s\n";
  if(audit.full)std::cout<<"结论: EXACT_COVER_VERIFIED\n";
  else std::cout<<"未覆盖见证: "<<showPoint(audit.witness)
    <<"\n结论: ABSOLUTE_REPRESENTATIVES_INCOMPLETE\n";
  return audit.full?0:3;
}

int verifyExactObligations(unsigned id,size_t state_limit=2000000){
  auto begin=Clock::now();construction_frontend::Document document(constructionSource(id));
  auto root=document.parse();auto labels=document.coverLabels();
  std::vector<construction_frontend::Ptr>part=root->kind==construction_frontend::Kind::Sum?
    root->child:std::vector<construction_frontend::Ptr>{root};
  for(auto&u:part)u=construction_frontend::copy(u);
  std::vector<construction_frontend::BranchPlacement>placement(part.size());
  size_t resumed=loadRepresentativeCheckpoint(id,part,placement);
  regular_lattice::Manager manager;regular_lattice::Id prior=manager.zero();
  bool ok=true;size_t total_states=0,total_cofactors=0;
  std::cout<<id<<" 构造：重放 "<<resumed
    <<" 个代表元变量；逐块精确检查 x 上下文包含关系\n";
  for(size_t i=0;i<part.size();++i){construction_frontend::LatticeMemo memo;
    auto contribution=construction_frontend::latticeMemo(part[i],manager,
      construction_frontend::LatticeView::Contribution,memo,&placement[i]);
    auto promised=construction_frontend::latticeMemo(part[i],manager,
      construction_frontend::LatticeView::AbsoluteWithCovered,memo,&placement[i]);
    regular_lattice::ContainmentSolver solver(manager,state_limit);
    auto audit=solver.audit({promised},{prior,contribution});
    total_states+=audit.states;total_cofactors+=audit.cofactors;
    std::cout<<"  "<<i+1<<". "<<(i<labels.size()?labels[i]:"?")
      <<" contained="<<(audit.contained?"yes":"no")
      <<" states="<<audit.states<<" nodes="<<manager.nodes();
    if(!audit.contained)std::cout<<" witness="<<showPoint(audit.witness,8);
    std::cout<<'\n'<<std::flush;
    if(!audit.contained){ok=false;break;}
    prior=manager.unite({prior,contribution});
  }
  std::cout<<"states="<<total_states<<" cofactors="<<total_cofactors
    <<" time="<<seconds(begin)<<" s\n结论: "
    <<(ok?"EXACT_CONTEXT_OBLIGATIONS_VERIFIED":"CONTEXT_PLACEMENT_PENDING")<<'\n';
  return ok?0:3;
}

struct ExactPlacementAudit{
  bool full=0;size_t states=0,cofactors=0,nodes=0;double seconds=0;
  regular_lattice::PadicPoint witness;
};

ExactPlacementAudit auditPlacement(const std::vector<construction_frontend::Ptr>&part,
  const std::vector<construction_frontend::BranchPlacement>&placement,size_t state_limit){
  auto begin=Clock::now();regular_lattice::Manager manager;std::vector<regular_lattice::Id>term;
  term.reserve(part.size());for(size_t i=0;i<part.size();++i){
    construction_frontend::LatticeMemo memo;term.push_back(construction_frontend::latticeMemo(
      part[i],manager,construction_frontend::LatticeView::Contribution,memo,&placement[i]));}
  regular_lattice::CoverageSolver solver(manager,state_limit);auto result=solver.audit(term);
  return {result.full,result.states,result.cofactors,manager.nodes(),seconds(begin),result.witness};
}

int verifyExplicitBranches(const fs::path&path,size_t state_limit=2000000){
  auto source=readFile(path);
  if(!recursive_script::read(source,false).complete())
    throw std::runtime_error("[明确分支] 文件含有未解除的 assume");
  construction_frontend::Document document(source);auto root=document.parse();
  explicit_branches::requireExplicit(root);
  std::vector<construction_frontend::Ptr>part=root->kind==construction_frontend::Kind::Sum?
    root->child:std::vector<construction_frontend::Ptr>{root};
  auto support=construction_frontend::packedCones(root);
  auto distinct=construction_frontend::distinctPacked(support);
  auto least=construction_frontend::minimumPacked(root);
  std::cout<<"所有分支按文件下标和输入顺序重放；没有调用位置搜索。\n"
    <<"最小模="<<least<<" 深度族="<<support.rows()<<" 互异="<<(distinct.ok?"yes":"no")
    <<'\n'<<std::flush;
  ExactPlacementAudit exact;
  try{exact=auditPlacement(part,std::vector<construction_frontend::BranchPlacement>(part.size()),state_limit);}
  catch(const std::runtime_error&e){if(std::string(e.what())!="[coverage] 状态上限")throw;
    std::cout<<"覆盖检查达到状态上限 "<<state_limit<<"；结论未定。\n结论: EXPLICIT_COVER_UNDECIDED\n";
    return 3;}
  std::cout<<"full="<<(exact.full?"yes":"no")<<" states="<<exact.states<<'\n';
  if(!exact.full)std::cout<<"未覆盖见证: "<<showPoint(exact.witness)<<'\n';
  bool ok=exact.full&&distinct.ok;
  std::cout<<"结论: "<<(ok?"EXPLICIT_COVER_VERIFIED":"EXPLICIT_COVER_INCOMPLETE")<<'\n';
  return ok?0:3;
}

bool exportExplicitBranches(unsigned id,construction_frontend::Document&document,
  const std::vector<construction_frontend::Ptr>&part,
  const std::vector<construction_frontend::BranchPlacement>&placement,
  size_t state_limit=2000000,const std::string&tag=""){
  explicit_branches::Writer writer;auto labels=document.coverLabels();
  auto script=recursive_script::read(constructionSource(id),false);
  for(const auto&[name,text]:script.definition){(void)text;writer.hint(document.named(name),name);}
  for(size_t i=0;i<part.size();++i)writer.add(part[i],placement[i],labels[i]);
  std::string body=writer.write();construction_frontend::Document replay(body);
  std::cout<<"已生成明确表达式 "<<body.size()<<" 字节，开始逐块回读核对。\n"<<std::flush;
  auto root=replay.parse();explicit_branches::requireExplicit(root);
  explicit_branches::Writer reread;
  for(const auto&label:labels)reread.add(replay.named(label),{},label);
  regular_lattice::Manager manager;std::vector<regular_lattice::Id>exported;
  for(size_t i=0;i<part.size();++i){construction_frontend::LatticeMemo before,after;
    std::cout<<"  回读 "<<i+1<<'/'<<part.size()<<" "<<labels[i]<<std::flush;
    auto original=construction_frontend::latticeMemo(part[i],manager,
      construction_frontend::LatticeView::Contribution,before,&placement[i]);
    auto written=construction_frontend::latticeMemo(replay.named(labels[i]),manager,
      construction_frontend::LatticeView::Contribution,after);
    if(original!=written&&!writer.sameRoot(reread,i)){regular_lattice::ContainmentSolver solver(manager,state_limit);
      if(!solver.audit({original},{written}).contained||!solver.audit({written},{original}).contained)
        throw std::runtime_error("[明确分支] 导出回读与搜索结果不一致: "+labels[i]);}
    exported.push_back(written);
    std::cout<<" 通过\n"<<std::flush;
  }
  regular_lattice::CoverageAudit checked;bool undecided=false;
  try{regular_lattice::CoverageSolver solver(manager,state_limit);checked=solver.audit(exported);}
  catch(const std::runtime_error&e){
    if(std::string(e.what())!="[coverage] 状态上限")throw;
    undecided=true;
  }
  std::string filename=std::to_string(id)+tag+(checked.full?".branches.nrec":".branches.candidate.nrec");
  auto path=executable_dir/".."/"examples"/filename;
  std::ofstream out(path,std::ios::binary|std::ios::trunc);
  if(!out)throw std::runtime_error("[明确分支] 无法写入 "+filename);
  out<<(checked.full?"# 已精确验证覆盖全集；深度互异请同时用 --verify-branches 检查。\n":
    undecided?"# 候选：覆盖检查达到状态上限，结论未定，不能作为完整覆盖证明。\n":
    "# 候选：尚未覆盖全集，不能作为完整覆盖证明。\n");
  if(!checked.full&&!undecided)out<<"# 未覆盖见证: "<<showPoint(checked.witness)<<'\n';
  out<<body;out.close();if(!out)throw std::runtime_error("[明确分支] 文件写入失败");
  std::cout<<"明确分支已导出: "<<filename<<"；逐块回读等价="<<part.size()<<'/'<<part.size()
    <<"；覆盖全集="<<(undecided?"undecided (state limit)":checked.full?"yes":"no")<<'\n'<<std::flush;
  return checked.full;
}

int exportCurrentBranches(unsigned id,size_t state_limit=2000000){
  construction_frontend::Document document(constructionSource(id));auto root=document.parse();
  std::vector<construction_frontend::Ptr>part=root->kind==construction_frontend::Kind::Sum?
    root->child:std::vector<construction_frontend::Ptr>{root};
  if(fs::exists(representativePath(id)))for(auto&u:part)u=construction_frontend::copy(u);
  std::vector<construction_frontend::BranchPlacement>placement(part.size());
  auto loaded=loadRepresentativeCheckpoint(id,part,placement);
  std::cout<<"读取 "<<loaded<<" 个已保存位置，其余使用当前默认候选。\n"<<std::flush;
  return exportExplicitBranches(id,document,part,placement,state_limit)?0:3;
}

int specifyPaper40Branches(size_t state_limit=2000000){
  construction_frontend::Document document(constructionSource(40));auto root=document.parse();
  auto part=root->child;auto labels=document.coverLabels();
  //第 4.20 节的四个上下文必须各自复制；其余同一节内部共享位置。
  for(size_t i=0;i<part.size();++i)if(labels[i]=="S420")part[i]=construction_frontend::copy(part[i]);
  auto placement=paper40_branches::assign(part,labels);
  return exportExplicitBranches(40,document,part,placement,state_limit,".paper")?0:3;
}

struct IncrementalPlacementAudit{
  regular_lattice::Manager manager;
  std::vector<construction_frontend::BranchPlacement>snapshot;
  std::vector<regular_lattice::Id>root;std::vector<bool>ready;
  std::vector<construction_frontend::LatticeMemo>memo;
  std::vector<std::unordered_map<const construction_frontend::Term*,
    std::vector<const construction_frontend::Term*>>>parent;
  std::vector<bool>topology_ready;
  //反例柱面只会追加，不会修改；与代表元根使用同一个 Manager 缓存。
  std::vector<regular_lattice::Id>cylinder;
  std::unique_ptr<regular_lattice::ContainmentSolver>cylinder_solver;
  size_t cylinder_solver_states=0,cylinder_solver_epoch=0;
  explicit IncrementalPlacementAudit(size_t blocks):snapshot(blocks),root(blocks),
    ready(blocks),memo(blocks),parent(blocks),topology_ready(blocks){}
};

void refreshPlacementRoots(
  const std::vector<construction_frontend::Ptr>&part,
  const std::vector<construction_frontend::BranchPlacement>&placement,
  IncrementalPlacementAudit&cache){
  for(size_t block=0;block<part.size();++block){
    if(!cache.topology_ready[block]){
      std::function<void(const construction_frontend::Ptr&,
        const construction_frontend::Term*)>walk=[&](const auto&u,const auto*parent){
          if(parent)cache.parent[block][u.get()].push_back(parent);
          for(const auto&v:u->child)walk(v,u.get());};
      walk(part[block],nullptr);cache.topology_ready[block]=true;}
    if(!cache.ready[block]||cache.snapshot[block]!=placement[block]){
      cache.memo[block]={};cache.root[block]=
        construction_frontend::latticeMemo(part[block],cache.manager,
          construction_frontend::LatticeView::Contribution,cache.memo[block],
          &placement[block]);
      cache.snapshot[block]=placement[block];cache.ready[block]=true;}}
}

ExactPlacementAudit auditPlacement(
  const std::vector<construction_frontend::Ptr>&part,
  const std::vector<construction_frontend::BranchPlacement>&placement,
  IncrementalPlacementAudit&cache,size_t state_limit){
  auto begin=Clock::now();refreshPlacementRoots(part,placement,cache);
  regular_lattice::CoverageSolver solver(cache.manager,state_limit);auto result=
    solver.audit(cache.root);
  return {result.full,result.states,result.cofactors,cache.manager.nodes(),
    seconds(begin),result.witness};
}

//CoverageSolver 给出的 prefix 已经是空柱面，但受坐标选择次序影响，
//往往固定了许多无关高素数。逐个删除各坐标的末位，并直接对当前并集
//取余因子；余因子仍为 0 时，扩大后的柱面同样严格未覆盖。
regular_lattice::PadicPoint generalizeUncoveredCylinder(
  const std::vector<construction_frontend::Ptr>&part,
  const std::vector<construction_frontend::BranchPlacement>&placement,
  regular_lattice::PadicPoint point){
  regular_lattice::Manager manager;std::vector<regular_lattice::Id>term;
  for(size_t block=0;block<part.size();++block){construction_frontend::LatticeMemo memo;
    term.push_back(construction_frontend::latticeMemo(part[block],manager,
      construction_frontend::LatticeView::Contribution,memo,&placement[block]));}
  auto cover=manager.unite(std::move(term));auto disjoint=[&](const auto&candidate){
    auto section=cover;auto coordinate=candidate.prefix;
    std::sort(coordinate.begin(),coordinate.end());
    for(const auto&[q,word]:coordinate)for(i8 digit:word){section=
        manager.restrictBranch(section,std::to_string((unsigned)q),q,digit);
      if(!section)return true;}
    return section==manager.zero();};
  if(!disjoint(point))throw std::runtime_error("[反例泛化] 初始柱面并非空集");
  std::sort(point.prefix.begin(),point.prefix.end());bool changed=true;
  while(changed){changed=false;for(size_t at=0;at<point.prefix.size();){
      if(point.prefix[at].second.empty()){point.prefix.erase(point.prefix.begin()+at);continue;}
      i8 digit=point.prefix[at].second.back();point.prefix[at].second.pop_back();
      if(disjoint(point)){changed=true;if(point.prefix[at].second.empty())
          point.prefix.erase(point.prefix.begin()+at);else ++at;}
      else point.prefix[at].second.push_back(digit),++at;}}
  return point;
}

struct PlacementMassAudit{
  long double mass=0;size_t states=0,cofactors=0,iterations=0,nodes=0;double seconds=0;
};

PlacementMassAudit auditPlacementMass(
  const std::vector<construction_frontend::Ptr>&part,
  const std::vector<construction_frontend::BranchPlacement>&placement,
  IncrementalPlacementAudit&cache,size_t state_limit=2000000){
  auto begin=Clock::now();refreshPlacementRoots(part,placement,cache);
  regular_lattice::ContainmentMassSolver solver(cache.manager,state_limit);
  auto result=solver.audit({cache.manager.one()},cache.root);
  return {result.mass,result.states,result.cofactors,result.iterations,
    cache.manager.nodes(),seconds(begin)};
}

int reportPlacementMass(unsigned id,size_t state_limit=2000000){
  construction_frontend::Document document(constructionSource(id));auto root=document.parse();
  std::vector<construction_frontend::Ptr>part=root->kind==construction_frontend::Kind::Sum?
    root->child:std::vector<construction_frontend::Ptr>{root};
  for(auto&u:part)u=construction_frontend::copy(u);
  std::vector<construction_frontend::BranchPlacement>placement(part.size());
  std::vector<std::vector<regular_lattice::PadicPoint>>history(part.size()+1);
  std::vector<regular_lattice::PadicPoint>cylinder_history;
  size_t resumed=loadRepresentativeCheckpoint(
    id,part,placement,&history,&cylinder_history);
  IncrementalPlacementAudit cache(part.size());auto mass=
    auditPlacementMass(part,placement,cache,state_limit);
  std::cout<<id<<" 构造：重放 "<<resumed<<" 个代表元变量，"
    <<history.back().size()<<" 个全局反例\n"
    <<"exact-remainder-mass="<<std::setprecision(18)<<(double)mass.mass
    <<" states="<<mass.states<<" cofactors="<<mass.cofactors
    <<" iterations="<<mass.iterations<<" nodes="<<mass.nodes
    <<" time="<<mass.seconds<<" s\n";
  auto exact=auditPlacement(part,placement,cache,state_limit);
  std::cout<<"full="<<(exact.full?"yes":"no")<<" exact-states="<<exact.states;
  if(!exact.full)std::cout<<" witness="<<showPoint(exact.witness,8);
  std::cout<<"\n结论: "<<(exact.full?"EXACT_COVER_VERIFIED":"PLACEMENT_MASS_REPORTED")<<'\n';
  return exact.full?0:3;
}

struct ExactObligationPlacementAudit{
  bool contained=0;size_t states=0,cofactors=0,nodes=0;double seconds=0;
  regular_lattice::PadicPoint witness;
};

bool hasCovered(const construction_frontend::Ptr&root){
  std::unordered_map<const construction_frontend::Term*,bool>memo;
  std::function<bool(const construction_frontend::Ptr&)>visit=[&](const auto&u){
    if(auto old=memo.find(u.get());old!=memo.end())return old->second;
    bool answer=u->kind==construction_frontend::Kind::Covered;
    for(const auto&v:u->child)answer=visit(v)||answer;
    return memo[u.get()]=answer;};
  return visit(root);
}

const std::vector<bool>&pureBlockMask(
  const std::vector<construction_frontend::Ptr>&part){
  using Key=std::vector<const construction_frontend::Term*>;
  thread_local std::map<Key,std::vector<bool>>cache;Key key;key.reserve(part.size());
  for(const auto&u:part)key.push_back(u.get());
  if(auto old=cache.find(key);old!=cache.end())return old->second;
  std::vector<bool>pure;pure.reserve(part.size());
  for(const auto&u:part)pure.push_back(!hasCovered(u));
  return cache.emplace(std::move(key),std::move(pure)).first->second;
}

//顶层是交换并；不含 x 的块没有任何前提，可在证明拓扑中
//先于全部条件块使用。这尤其使 44 的纯具体 REPAIR42 真正成为
//修补池，而不必被源文件的叙述顺序限制在空缺之后。
bool availableBefore(const std::vector<construction_frontend::Ptr>&part,
  size_t candidate,size_t block){
  return candidate!=block&&(candidate<block||pureBlockMask(part)[candidate]);
}

ExactObligationPlacementAudit auditObligationPlacement(
  const std::vector<construction_frontend::Ptr>&part,size_t block,
  const std::vector<construction_frontend::BranchPlacement>&placement,size_t state_limit,
  uint64_t branch_salt=0){
  auto begin=Clock::now();regular_lattice::Manager manager;regular_lattice::Id prior=manager.zero();
  for(size_t i=0;i<part.size();++i)if(availableBefore(part,i,block)){
    construction_frontend::LatticeMemo memo;
    auto contribution=construction_frontend::latticeMemo(part[i],manager,
      construction_frontend::LatticeView::Contribution,memo,&placement[i]);
    prior=manager.unite({prior,contribution});}
  construction_frontend::LatticeMemo memo;
  auto contribution=construction_frontend::latticeMemo(part[block],manager,
    construction_frontend::LatticeView::Contribution,memo,&placement[block]);
  auto promised=construction_frontend::latticeMemo(part[block],manager,
    construction_frontend::LatticeView::AbsoluteWithCovered,memo,&placement[block]);
  regular_lattice::ContainmentSolver solver(manager,state_limit,branch_salt);
  auto result=solver.audit({promised},{prior,contribution});
  return {result.contained,result.states,result.cofactors,manager.nodes(),
    seconds(begin),result.witness};
}

//逐步录入 hole 类型时，只检查 x{$A}；尚未具名的裸 x 保持为0。
//这样已证明的局部灰格不会因同一块里仍有待录入位置而无法单独验收。
ExactObligationPlacementAudit auditTypedObligationPlacement(
  const std::vector<construction_frontend::Ptr>&part,size_t block,
  const std::vector<construction_frontend::BranchPlacement>&placement,size_t state_limit){
  auto begin=Clock::now();regular_lattice::Manager manager;regular_lattice::Id prior=manager.zero();
  for(size_t i=0;i<block;++i){
    construction_frontend::LatticeMemo memo;prior=manager.unite({prior,
      construction_frontend::latticeMemo(part[i],manager,
        construction_frontend::LatticeView::Contribution,memo,&placement[i])});}
  construction_frontend::LatticeMemo memo;auto contribution=
    construction_frontend::latticeMemo(part[block],manager,
      construction_frontend::LatticeView::Contribution,memo,&placement[block]);
  auto promised=construction_frontend::latticeMemo(part[block],manager,
    construction_frontend::LatticeView::AbsoluteTypedCovered,memo,&placement[block]);
  regular_lattice::ContainmentSolver solver(manager,state_limit);auto result=
    solver.audit({promised},{prior,contribution});
  return {result.contained,result.states,result.cofactors,manager.nodes(),
    seconds(begin),result.witness};
}

//构造的叙述顺序本身已经给出一个充分条件：每个 x 只使用此前块。
//联合搜索采用这个更强、也更容易复核的版本；这样求解后面的块时，
//不会悄悄破坏已经验收的前缀。
ExactObligationPlacementAudit auditChronologicalObligationPlacement(
  const std::vector<construction_frontend::Ptr>&part,size_t block,
  const std::vector<construction_frontend::BranchPlacement>&placement,size_t state_limit,
  uint64_t branch_salt=0){
  auto begin=Clock::now();regular_lattice::Manager manager;regular_lattice::Id prior=manager.zero();
  for(size_t i=0;i<block;++i){construction_frontend::LatticeMemo memo;
    prior=manager.unite({prior,construction_frontend::latticeMemo(part[i],manager,
      construction_frontend::LatticeView::Contribution,memo,&placement[i])});}
  construction_frontend::LatticeMemo memo;auto contribution=
    construction_frontend::latticeMemo(part[block],manager,
      construction_frontend::LatticeView::Contribution,memo,&placement[block]);
  auto promised=construction_frontend::latticeMemo(part[block],manager,
    construction_frontend::LatticeView::AbsoluteWithCovered,memo,&placement[block]);
  regular_lattice::ContainmentSolver solver(manager,state_limit,branch_salt);auto result=
    solver.audit({promised},{prior,contribution});
  return {result.contained,result.states,result.cofactors,manager.nodes(),
    seconds(begin),result.witness};
}

long double obligationPlacementMass(
  const std::vector<construction_frontend::Ptr>&part,size_t block,
  const std::vector<construction_frontend::BranchPlacement>&placement,
  size_t state_limit=200000){
  regular_lattice::Manager manager;regular_lattice::Id prior=manager.zero();
  for(size_t i=0;i<part.size();++i)if(availableBefore(part,i,block)){
    construction_frontend::LatticeMemo memo;
    auto contribution=construction_frontend::latticeMemo(part[i],manager,
      construction_frontend::LatticeView::Contribution,memo,&placement[i]);
    prior=manager.unite({prior,contribution});}
  construction_frontend::LatticeMemo memo;
  auto contribution=construction_frontend::latticeMemo(part[block],manager,
    construction_frontend::LatticeView::Contribution,memo,&placement[block]);
  auto promised=construction_frontend::latticeMemo(part[block],manager,
    construction_frontend::LatticeView::AbsoluteWithCovered,memo,&placement[block]);
  regular_lattice::ContainmentMassSolver solver(manager,state_limit);
  return solver.audit({promised},{prior,contribution}).mass;
}

struct PrefixMassAudit{long double score=0,earlier=0,current=0;};

PrefixMassAudit prefixPlacementMass(
  const std::vector<construction_frontend::Ptr>&part,size_t last,
  const std::vector<construction_frontend::BranchPlacement>&placement,
  size_t state_limit=200000){
  regular_lattice::Manager manager;regular_lattice::Id prior=manager.zero();
  const auto&pure=pureBlockMask(part);for(size_t i=0;i<part.size();++i)if(pure[i]){
    construction_frontend::LatticeMemo memo;
    auto contribution=construction_frontend::latticeMemo(part[i],manager,
      construction_frontend::LatticeView::Contribution,memo,&placement[i]);
    prior=manager.unite({prior,contribution});}
  PrefixMassAudit answer;
  for(size_t i=0;i<=last;++i){construction_frontend::LatticeMemo memo;
    auto contribution=construction_frontend::latticeMemo(part[i],manager,
      construction_frontend::LatticeView::Contribution,memo,&placement[i]);
    auto promised=construction_frontend::latticeMemo(part[i],manager,
      construction_frontend::LatticeView::AbsoluteWithCovered,memo,&placement[i]);
    regular_lattice::ContainmentMassSolver solver(manager,state_limit);
    long double mass=pure[i]?0:solver.audit({promised},{prior,contribution}).mass;
    if(i==last)answer.current=mass;else answer.earlier+=mass;
    if(!pure[i])prior=manager.unite({prior,contribution});
  }
  answer.score=answer.current+1024*answer.earlier;return answer;
}

//联合裸洞 CSP 需要比 availableBefore 更强的排序依据：候选必须按论文
//顺序保住此前每个 x，而不能借用尚未叙述的纯块。这里只用于给候选排序；
//质量为 0 后仍会再由布尔 ContainmentSolver 独立确认。
PrefixMassAudit chronologicalPrefixPlacementMass(
  const std::vector<construction_frontend::Ptr>&part,size_t last,
  const std::vector<construction_frontend::BranchPlacement>&placement,
  size_t state_limit=200000){
  regular_lattice::Manager manager;regular_lattice::Id prior=manager.zero();
  PrefixMassAudit answer;for(size_t i=0;i<=last;++i){
    construction_frontend::LatticeMemo memo;auto contribution=
      construction_frontend::latticeMemo(part[i],manager,
        construction_frontend::LatticeView::Contribution,memo,&placement[i]);
    auto promised=construction_frontend::latticeMemo(part[i],manager,
      construction_frontend::LatticeView::AbsoluteWithCovered,memo,&placement[i]);
    regular_lattice::ContainmentMassSolver solver(manager,state_limit);long double mass=
      solver.audit({promised},{prior,contribution}).mass;
    if(i==last)answer.current=mass;else answer.earlier+=mass;
    prior=manager.unite({prior,contribution});}
  answer.score=answer.current+1024*answer.earlier;return answer;
}

std::vector<std::vector<i8>> localPlacementOptions(const construction_frontend::Term*u,
  const std::vector<i8>&current){
  if(u->kind==construction_frontend::Kind::Atom)
    return construction_frontend::atomOptions(u);
  std::vector<std::vector<i8>>answer{current};i8 last=u->prime;
  for(i8 i=0;i<last;++i)for(i8 j=i+1;j<last;++j){auto p=current;
    std::swap(p[i],p[j]);answer.push_back(std::move(p));}
  for(i8 level=1;level<u->power;++level){size_t at=u->prime+level-1;
    for(i8 digit=0;digit<u->prime;++digit)if(digit!=current[at]){auto p=current;
      p[at]=digit;answer.push_back(std::move(p));}}
  return answer;
}

size_t improveGlobalPointPlacement(const std::vector<construction_frontend::Ptr>&part,
  const std::vector<regular_lattice::PadicPoint>&point,
  std::vector<construction_frontend::BranchPlacement>&placement,size_t rounds,
  size_t fixed_prefix,const std::set<size_t>&fixed_block,size_t&candidates){
  using Byte=uint8_t;std::vector<std::vector<const construction_frontend::Term*>>variable(part.size());
  for(size_t block=fixed_prefix;block<part.size();++block)if(!fixed_block.contains(block)){
    variable[block]=construction_frontend::placementVariables(part[block]);
    for(const auto*u:variable[block])if(!placement[block].contains(u)){
      placement[block][u]=construction_frontend::defaultPlacement(u);}
  }
  std::vector<std::vector<Byte>>inside(part.size(),std::vector<Byte>(point.size()));
  std::vector<uint16_t>cover(point.size());
  for(size_t block=0;block<part.size();++block)for(size_t at=0;at<point.size();++at){
    inside[block][at]=construction_frontend::TermPointEvaluator(
      point[at],placement[block]).contains(part[block]);cover[at]+=inside[block][at];}
  auto missing=[&](){return (size_t)std::count(cover.begin(),cover.end(),0);};
  size_t uncovered=missing();
  for(size_t round=0;round<rounds&&uncovered;++round){bool changed=0;
    for(size_t block=fixed_prefix;block<part.size()&&uncovered;++block){
      if(fixed_block.contains(block))continue;
      for(const auto*u:variable[block]){auto original=placement[block][u];
        auto option=localPlacementOptions(u,original);size_t best=0,best_missing=uncovered;
        std::vector<std::vector<Byte>>candidate(option.size(),std::vector<Byte>(point.size()));
        std::atomic<size_t>next=0;size_t threads=std::min(option.size(),
          std::max<size_t>(1,std::thread::hardware_concurrency()));std::vector<std::thread>pool;
        for(size_t t=0;t<threads;++t)pool.emplace_back([&]{while(1){size_t choice=next++;
          if(choice>=option.size())return;
          auto trial=placement[block];trial[u]=option[choice];
          size_t miss=0;for(size_t at=0;at<point.size();++at){Byte value=
              construction_frontend::TermPointEvaluator(point[at],trial).contains(part[block]);
            candidate[choice][at]=value;
            miss+=(int)cover[at]-(int)inside[block][at]+value==0;}
          (void)miss;
        }});for(auto&t:pool)t.join();candidates+=option.size();
        //miss 可能超过255，重新由已算出的 bitmap 汇总，避免原子竞争。
        for(size_t choice=0;choice<option.size();++choice){size_t miss=0;
          for(size_t at=0;at<point.size();++at)
            miss+=(int)cover[at]-(int)inside[block][at]+candidate[choice][at]==0;
          if(miss<best_missing)best_missing=miss,best=choice;}
        if(best_missing<uncovered){changed=1;placement[block][u]=option[best];
          for(size_t at=0;at<point.size();++at){cover[at]=(uint16_t)((int)cover[at]-
              inside[block][at]+candidate[best][at]);inside[block][at]=candidate[best][at];}
          uncovered=best_missing;}
      }
    }
    if(!changed)break;
  }
  return missing();
}

using PlacementLink=std::pair<const construction_frontend::Term*,
  const construction_frontend::Term*>; //master Split, slave Arrow

std::vector<PlacementLink>splitArrowLinks(const construction_frontend::Ptr&root){
  using construction_frontend::Kind;std::vector<PlacementLink>answer;
  std::set<const construction_frontend::Term*>seen;
  std::function<void(const construction_frontend::Ptr&)>walk=[&](const auto&u){
    if(!seen.insert(u.get()).second)return;
    if(u->kind==Kind::Sum)for(const auto&a:u->child)if(a->kind==Kind::Split)
      for(const auto&b:u->child)if(b->kind==Kind::Arrow&&a->prime==b->prime&&
          b->power==a->power+1)answer.push_back({a.get(),b.get()});
    for(const auto&v:u->child)walk(v);
  };walk(root);return answer;
}

void applyPlacementLinks(const std::vector<PlacementLink>&link,
  construction_frontend::BranchPlacement&placement){
  for(const auto&[master,slave]:link){if(!placement.contains(master))
      placement[master]=construction_frontend::defaultPlacement(master);
    if(!placement.contains(slave))placement[slave]=
      construction_frontend::defaultPlacement(slave);
    const auto&frame=placement[master];auto joined=placement[slave];
    //q(...) + q²↑(...) 是同一个 q↑ 的一次展开：外层六个有限支
    //与尾中的六个有限支共用整套重标，而省略的旧末支又是
    //q²↑ 的第一层前缀。只连前缀会放大到不属于原记号的搜索空间。
    if(joined.size()<slave->prime+slave->power-1)
      joined.resize(slave->prime+slave->power-1,slave->prime-1);
    for(i8 old=0;old<slave->prime;++old)joined[old]=frame[old];
    joined[slave->prime]=frame[master->prime-1];
    placement[slave]=std::move(joined);
  }
}

void applyGlobalDigitPermutation(const std::vector<construction_frontend::Ptr>&part,
  std::vector<construction_frontend::BranchPlacement>&placement,size_t begin,size_t end,
  i8 q,const std::vector<i8>&permutation){
  for(size_t block=begin;block<end;++block){auto variable=
      construction_frontend::placementVariables(part[block]);
    for(const auto*u:variable){if(!placement[block].contains(u))
        placement[block][u]=construction_frontend::defaultPlacement(u);
      auto&digit=placement[block][u];
      if(u->kind==construction_frontend::Kind::Atom){i8 n=u->value;size_t at=0;
        for(i8 p=2;p<=n/p;++p)if(n%p==0){while(n%p==0){n/=p;
            if(p==q)digit[at]=permutation[digit[at]];
            ++at;}}
        if(n>1&&n==q)digit[at]=permutation[digit[at]];
      }else if(u->prime==q)for(auto&x:digit)x=permutation[x];}
  }
}

bool improvePrefixGroupShifts(const std::vector<construction_frontend::Ptr>&part,
  size_t block,std::vector<construction_frontend::BranchPlacement>&placement,
  size_t&candidates,size_t rounds=4){
  auto current=prefixPlacementMass(part,block,placement);bool any=false;
  for(size_t round=0;round<rounds;++round){bool changed=false;
    for(auto [begin,end]:std::vector<std::pair<size_t,size_t>>{{0,block},{block,block+1}}){
      if(begin==end)continue;
      for(i8 q:{2ull,3ull,5ull,7ull}){size_t best=0;PrefixMassAudit best_mass=current;
        std::vector<std::vector<construction_frontend::BranchPlacement>>trial(q);
        std::vector<PrefixMassAudit>mass(q);trial[0]=placement;mass[0]=current;
        parallelTeam().run(q-1,[&](size_t job){i8 shift=job+1;
          std::vector<i8>permutation(q);for(i8 i=0;i<q;++i)permutation[i]=(i+shift)%q;
          trial[shift]=placement;applyGlobalDigitPermutation(
            part,trial[shift],begin,end,q,permutation);
          mass[shift]=prefixPlacementMass(part,block,trial[shift]);});
        candidates+=q-1;for(i8 shift=1;shift<q;++shift)
          if(mass[shift].score+1e-18L<best_mass.score)
            best=shift,best_mass=mass[shift];
        if(best){placement=std::move(trial[best]);current=best_mass;changed=any=true;}
      }
    }
    if(!changed)break;
  }
  return any;
}

struct NakedAlignment{
  bool changed=0,full=0;size_t candidates=0;long double mass=1,score=1;
};

std::vector<std::pair<const construction_frontend::Term*,i8>> coveredAncestors(
  const construction_frontend::Ptr&root,const construction_frontend::Term*target){
  using construction_frontend::Kind;
  std::vector<std::pair<const construction_frontend::Term*,i8>>answer,path;
  std::function<bool(const construction_frontend::Ptr&)>find=[&](const auto&u){
    if(u.get()==target){answer=path;return true;}
    for(size_t i=0;i<u->child.size();++i){bool branch=
        u->kind==Kind::Split||u->kind==Kind::Arrow;
      if(branch)path.push_back({u.get(),(i8)i});
      if(find(u->child[i]))return true;
      if(branch)path.pop_back();}
    return false;};
  find(root);return answer;
}

//只取一个 x 在整式中所承诺的那一块。这不能只看分支祖先：
//若 x 出现在 A·x·B 中，它的义务是 A·B，而不是整个外层圆柱。
regular_lattice::Id coveredOccurrenceLattice(
  const construction_frontend::Ptr&root,const construction_frontend::Term*target,
  regular_lattice::Manager&manager,
  const construction_frontend::BranchPlacement&placement){
  using namespace construction_frontend;using RL=regular_lattice::Id;
  std::unordered_map<const Term*,bool>has_memo;
  std::function<bool(const Ptr&)>has=[&](const Ptr&u){
    if(auto old=has_memo.find(u.get());old!=has_memo.end())return old->second;
    bool answer=u.get()==target;for(const auto&v:u->child)answer=has(v)||answer;
    return has_memo[u.get()]=answer;};
  LatticeMemo ordinary;std::unordered_map<const Term*,RL>memo;
  std::function<RL(const Ptr&)>visit=[&](const Ptr&u)->RL{
    if(!has(u))return manager.zero();
    if(auto old=memo.find(u.get());old!=memo.end())return old->second;
    auto save=[&](RL value){memo.emplace(u.get(),value);return value;};
    if(u.get()==target)return save(u->child.empty()?manager.one():
      latticeMemo(u->child.front(),manager,LatticeView::AbsoluteWithCovered,
        ordinary,&placement));
    if(u->kind==Kind::Covered)return save(u->child.empty()?manager.zero():visit(u->child.front()));
    if(u->kind==Kind::Sum){std::vector<RL>term;for(const auto&v:u->child)
        if(has(v))term.push_back(visit(v));
      return save(manager.unite(std::move(term)));}
    if(u->kind==Kind::Product){RL answer=manager.one();for(const auto&v:u->child)
        answer=manager.graft(answer,has(v)?visit(v):latticeMemo(v,manager,
          LatticeView::Contribution,ordinary,&placement));
      return save(answer);}
    if(u->kind!=Kind::Split&&u->kind!=Kind::Arrow)return save(manager.zero());
    std::vector<RL>child(u->prime,manager.zero());
    for(size_t i=0;i<u->child.size();++i)if(has(u->child[i]))child[i]=visit(u->child[i]);
    i8 recursive_pos=u->prime-1;if(auto at=placement.find(u.get());at!=placement.end()){
      const auto&p=at->second;std::vector<RL>moved(u->prime,manager.zero());
      for(i8 old=0;old<u->prime;++old)moved[p[old]]=child[old];
      child=std::move(moved);recursive_pos=p[u->prime-1];}
    RL answer=manager.tree(std::to_string((unsigned)u->prime),u->prime,
      u->kind==Kind::Arrow,recursive_pos,std::move(child));
    for(i8 level=1;level<u->power;++level){i8 pos=u->prime-1;
      if(auto at=placement.find(u.get());at!=placement.end()&&
          at->second.size()>u->prime+level-1)pos=at->second[u->prime+level-1];
      std::vector<RL>prefix(u->prime,manager.zero());prefix[pos]=answer;
      answer=manager.tree(std::to_string((unsigned)u->prime),u->prime,0,
        u->prime-1,std::move(prefix));}
    return save(answer);};
  return visit(root);
}

//同一顶层块可以写成 A+B+C+D，而 C 中的 x 本来就允许引用左边已经
//完成的 A、B。这里只沿 target 的祖先路径，在每个 Sum 节点加入它左侧
//兄弟，再把所得贡献放回外层乘积与分支；右侧兄弟永远不可见。因此这是
//论文叙述顺序的精确编译，不是把整个当前块都提前加入 cover。
regular_lattice::Id earlierOccurrenceLattice(
  const construction_frontend::Ptr&root,const construction_frontend::Term*target,
  regular_lattice::Manager&manager,
  const construction_frontend::BranchPlacement&placement){
  using namespace construction_frontend;using RL=regular_lattice::Id;
  std::unordered_map<const Term*,bool>has_memo;
  std::function<bool(const Ptr&)>has=[&](const Ptr&u){
    if(auto old=has_memo.find(u.get());old!=has_memo.end())return old->second;
    if(u->kind==Kind::Covered)return has_memo[u.get()]=u.get()==target;
    bool answer=u.get()==target;for(const auto&v:u->child)answer=has(v)||answer;
    return has_memo[u.get()]=answer;};
  LatticeMemo ordinary;std::unordered_map<const Term*,RL>memo;
  std::function<RL(const Ptr&)>visit=[&](const Ptr&u)->RL{
    if(!has(u)||u.get()==target)return manager.zero();
    if(auto old=memo.find(u.get());old!=memo.end())return old->second;
    auto save=[&](RL value){memo.emplace(u.get(),value);return value;};
    if(u->kind==Kind::Covered)return save(manager.zero());
    if(u->kind==Kind::Sum){std::vector<RL>term;
      for(const auto&v:u->child){if(has(v)){term.push_back(visit(v));break;}
        term.push_back(latticeMemo(v,manager,LatticeView::Contribution,
          ordinary,&placement));}
      return save(manager.unite(std::move(term)));}
    if(u->kind==Kind::Product){RL answer=manager.one();for(const auto&v:u->child)
        answer=manager.graft(answer,has(v)?visit(v):latticeMemo(v,manager,
          LatticeView::Contribution,ordinary,&placement));
      return save(answer);}
    if(u->kind!=Kind::Split&&u->kind!=Kind::Arrow)return save(manager.zero());
    std::vector<RL>child(u->prime,manager.zero());
    for(size_t i=0;i<u->child.size();++i)if(has(u->child[i]))child[i]=visit(u->child[i]);
    i8 recursive_pos=u->prime-1;if(auto at=placement.find(u.get());at!=placement.end()){
      const auto&p=at->second;std::vector<RL>moved(u->prime,manager.zero());
      for(i8 old=0;old<u->prime;++old)moved[p[old]]=child[old];
      child=std::move(moved);recursive_pos=p[u->prime-1];}
    RL answer=manager.tree(std::to_string((unsigned)u->prime),u->prime,
      u->kind==Kind::Arrow,recursive_pos,std::move(child));
    for(i8 level=1;level<u->power;++level){i8 pos=u->prime-1;
      if(auto at=placement.find(u.get());at!=placement.end()&&
          at->second.size()>u->prime+level-1)pos=at->second[u->prime+level-1];
      std::vector<RL>prefix(u->prime,manager.zero());prefix[pos]=answer;
      answer=manager.tree(std::to_string((unsigned)u->prime),u->prime,0,
        u->prime-1,std::move(prefix));}
    return save(answer);};
  return visit(root);
}

//列出上式中 earlierOccurrenceLattice 真正读取的当前块代表元。此前顶层块
//在本次 CSP 中保持固定，无需重复记录；同一 Sum 左侧兄弟及 Product 的
//其余因子则可能被别的 x 同时移动，必须成为候选行的共享依赖列。
std::vector<const construction_frontend::Term*> earlierOccurrenceVariables(
  const construction_frontend::Ptr&root,const construction_frontend::Term*target){
  using namespace construction_frontend;std::unordered_map<const Term*,bool>has_memo;
  std::function<bool(const Ptr&)>has=[&](const Ptr&u){
    if(auto old=has_memo.find(u.get());old!=has_memo.end())return old->second;
    if(u->kind==Kind::Covered)return has_memo[u.get()]=u.get()==target;
    bool answer=u.get()==target;for(const auto&v:u->child)answer=has(v)||answer;
    return has_memo[u.get()]=answer;};
  std::set<const Term*>seen;std::vector<const Term*>answer;
  std::function<void(const Ptr&)>add=[&](const Ptr&u){
    if(u->kind==Kind::Covered)return;
    for(const auto&v:u->child)add(v);
    if((u->kind==Kind::Atom||u->kind==Kind::Split||u->kind==Kind::Arrow)&&
        !u->fixed_placement&&seen.insert(u.get()).second)answer.push_back(u.get());};
  std::function<void(const Ptr&)>walk=[&](const Ptr&u){
    if(u.get()==target||u->kind==Kind::Covered)return;
    if(u->kind==Kind::Sum){for(const auto&v:u->child){if(has(v)){walk(v);break;}add(v);}
      return;}
    if(u->kind==Kind::Product){for(const auto&v:u->child)if(has(v))walk(v);else add(v);
      return;}
    for(const auto&v:u->child)if(has(v)){walk(v);break;}};
  walk(root);return answer;
}

long double nakedCylinderMass(const std::vector<construction_frontend::Ptr>&part,
  size_t block,const construction_frontend::Term*target,
  const std::vector<construction_frontend::BranchPlacement>&placement){
  regular_lattice::Manager manager;regular_lattice::Id available=manager.zero();
  for(size_t i=0;i<part.size();++i)if(i==block||availableBefore(part,i,block)){
    construction_frontend::LatticeMemo memo;
    auto contribution=construction_frontend::latticeMemo(part[i],manager,
      construction_frontend::LatticeView::Contribution,memo,&placement[i]);
    available=manager.unite({available,contribution});}
  auto promised=coveredOccurrenceLattice(part[block],target,manager,placement[block]);
  regular_lattice::ContainmentMassSolver solver(manager,200000);
  return solver.audit({promised},{available}).mass;
}

std::vector<const construction_frontend::Term*> nakedCoveredTerms(
  const construction_frontend::Ptr&root){
  std::vector<const construction_frontend::Term*>answer;
  std::function<void(const construction_frontend::Ptr&)>walk=[&](const auto&u){
    if(u->kind==construction_frontend::Kind::Covered){
      if(construction_frontend::nakedCovered(u.get()))answer.push_back(u.get());
      //child 是这个 x 的证明类型，不是当前贡献中嵌套的新义务。
      return;}
    for(const auto&v:u->child)walk(v);};
  walk(root);return answer;
}

std::vector<const construction_frontend::Term*> coveredTerms(
  const construction_frontend::Ptr&root){
  std::vector<const construction_frontend::Term*>answer;
  std::function<void(const construction_frontend::Ptr&)>walk=[&](const auto&u){
    if(u->kind==construction_frontend::Kind::Covered){answer.push_back(u.get());return;}
    for(const auto&v:u->child)walk(v);};
  walk(root);return answer;
}

long double nakedCylindersMass(const std::vector<construction_frontend::Ptr>&part,
  size_t block,const std::vector<const construction_frontend::Term*>&target,
  const std::vector<construction_frontend::BranchPlacement>&placement){
  regular_lattice::Manager manager;regular_lattice::Id available=manager.zero();
  for(size_t i=0;i<part.size();++i)if(i==block||availableBefore(part,i,block)){
    construction_frontend::LatticeMemo memo;
    auto contribution=construction_frontend::latticeMemo(part[i],manager,
      construction_frontend::LatticeView::Contribution,memo,&placement[i]);
    available=manager.unite({available,contribution});}
  long double answer=0;for(const auto*x:target){auto promised=
      coveredOccurrenceLattice(part[block],x,manager,placement[block]);
    regular_lattice::ContainmentMassSolver solver(manager,200000);
    answer+=solver.audit({promised},{available}).mass;}
  return answer;
}

struct NakedSearchAudit{bool changed=0;size_t candidates=0;long double mass=1,score=2;};

NakedSearchAudit improveNakedCylinder(
  const std::vector<construction_frontend::Ptr>&part,size_t block,
  const std::vector<const construction_frontend::Term*>&target,
  std::vector<construction_frontend::BranchPlacement>&placement,size_t rounds=1){
  std::vector<std::vector<PlacementLink>>link(block+1);
  std::vector<std::pair<size_t,const construction_frontend::Term*>>variable;
  for(size_t owner=block;owner<=block;++owner){link[owner]=splitArrowLinks(part[owner]);
    for(const auto*u:construction_frontend::placementVariables(part[owner])){
      variable.push_back({owner,u});if(!placement[owner].contains(u))
        placement[owner][u]=construction_frontend::defaultPlacement(u);}
    applyPlacementLinks(link[owner],placement[owner]);}
  NakedSearchAudit answer;answer.mass=nakedCylindersMass(part,block,target,placement);
  answer.score=obligationPlacementMass(part,block,placement);
  for(size_t round=0;round<rounds&&answer.mass>1e-18L;++round){bool changed=false;
    for(const auto&[owner,u]:variable){auto original=placement[owner][u];
      auto option=localPlacementOptions(u,original);
      std::vector<long double>score(option.size());
      parallelTeam().run(option.size(),[&](size_t choice){auto trial=placement;
        trial[owner][u]=option[choice];applyPlacementLinks(link[owner],trial[owner]);
        score[choice]=obligationPlacementMass(part,block,trial);});
      answer.candidates+=option.size();size_t best=0;long double best_score=answer.score;
      for(size_t choice=0;choice<option.size();++choice)
        if(score[choice]+1e-15L<best_score)best=choice,best_score=score[choice];
      if(best){changed=answer.changed=true;placement[owner][u]=option[best];
        applyPlacementLinks(link[owner],placement[owner]);answer.score=best_score;
        answer.mass=nakedCylindersMass(part,block,target,placement);}
    }
    if(!changed)break;
  }
  return answer;
}

NakedSearchAudit escapeNakedCylinder(
  const std::vector<construction_frontend::Ptr>&part,size_t block,
  const std::vector<const construction_frontend::Term*>&target,
  std::vector<construction_frontend::BranchPlacement>&placement,uint64_t seed,
  size_t waves=8,size_t population=256){
  std::vector<std::vector<PlacementLink>>link(block+1);
  std::vector<std::pair<size_t,const construction_frontend::Term*>>variable;
  for(size_t owner=block;owner<=block;++owner){link[owner]=splitArrowLinks(part[owner]);
    for(const auto*u:construction_frontend::placementVariables(part[owner])){
      variable.push_back({owner,u});if(!placement[owner].contains(u))
        placement[owner][u]=construction_frontend::defaultPlacement(u);}
    applyPlacementLinks(link[owner],placement[owner]);}
  NakedSearchAudit answer;
  answer.mass=nakedCylindersMass(part,block,target,placement);
  answer.score=obligationPlacementMass(part,block,placement);if(variable.empty())return answer;

  auto perturb=[&](std::vector<construction_frontend::BranchPlacement>&trial,
      size_t wave,size_t job){std::mt19937_64 random(seed+0x9e3779b97f4a7c15ULL*(
        1+job+population*wave));
    //整个已验证前缀同时重标不破坏它的内部包含关系，
    //但会改变它与新区块的对齐。这比逐个破坏旧代表元更有效。
    if(job%8==1){i8 q=std::array<i8,4>{2,3,5,7}[(job/8+wave)%4];
      std::vector<i8>permutation(q);std::iota(permutation.begin(),permutation.end(),0);
      std::shuffle(permutation.begin(),permutation.end(),random);
      size_t begin=block,end=block+1;
      if(begin<end)applyGlobalDigitPermutation(part,trial,begin,end,q,permutation);}
    static constexpr std::array<size_t,8>scale{1,2,4,8,16,32,64,128};
    size_t mutations=std::min(variable.size(),scale[(job+3*wave)%scale.size()]);
    for(size_t k=0;k<mutations;++k){auto[owner,u]=variable[random()%variable.size()];
      auto option=localPlacementOptions(u,trial[owner][u]);
      trial[owner][u]=option[random()%option.size()];}
    applyPlacementLinks(link[block],trial[block]);};

  for(size_t wave=0;wave<waves;++wave){std::vector<long double>score(population);
    parallelTeam().run(population,[&](size_t job){auto trial=placement;
      perturb(trial,wave,job);score[job]=obligationPlacementMass(part,block,trial);});
    answer.candidates+=population;size_t best=population;long double best_score=answer.score;
    for(size_t job=0;job<population;++job)if(score[job]+1e-15L<best_score)
      best_score=score[job],best=job;
    if(best==population)continue;
    auto trial=placement;perturb(trial,wave,best);
    auto polished=improveNakedCylinder(part,block,target,trial,1);
    answer.candidates+=polished.candidates;
    if(polished.score+1e-15L<answer.score){placement=std::move(trial);
      answer.changed=true;answer.mass=polished.mass;answer.score=polished.score;}
  }
  return answer;
}

/*
给定一个精确反例点，沿 AST 反向恢复能包含它的具体代表元。
和式枚举一项，积式同时匹配各因子，箭头只需枚举“立即退出”和
“跳过当前相同数码段后退出”。它生成的是整条路径的联动候选，
正好补上单变量坐标下降无法穿过的门槛。
*/
std::vector<construction_frontend::BranchPlacement> pointFittingPlacements(
  const construction_frontend::Ptr&root,const regular_lattice::PadicPoint&point,
  construction_frontend::BranchPlacement initial,size_t limit=256){
  using namespace construction_frontend;using Continue=std::function<void()>;
  std::vector<BranchPlacement>answer;std::array<size_t,128>depth{};
  auto finish=[&](){if(answer.size()<limit)answer.push_back(initial);};
  std::function<void(const Ptr&,const Continue&)>visit;
  visit=[&](const Ptr&u,const Continue&next){if(answer.size()>=limit)return;
    if(u->kind==Kind::Empty||u->kind==Kind::Covered)return;
    if(u->kind==Kind::Unit){next();return;}
    if(u->kind==Kind::Atom){auto saved_depth=depth;auto saved_placement=initial;
      for(const auto&option:atomOptions(u.get())){depth=saved_depth;initial=saved_placement;
        size_t digit_at=0;i8 n=u->value;bool match=true;
        for(i8 q=2;q<=n/q&&match;++q)if(n%q==0){size_t begin=digit_at;
          while(n%q==0)n/=q,++digit_at;
          for(size_t level=digit_at-begin;level-->0;)if(
              point.digit(q,depth[q]++)!=option[begin+level]){match=false;break;}}
        if(match&&n>1)match=point.digit(n,depth[n]++)==option[digit_at++];
        if(match){initial[u.get()]=option;next();if(answer.size()>=limit)break;}}
      depth=saved_depth;initial=std::move(saved_placement);return;}
    if(u->kind==Kind::Sum){auto saved_depth=depth;auto saved_placement=initial;
      for(const auto&v:u->child){depth=saved_depth;initial=saved_placement;visit(v,next);
        if(answer.size()>=limit)break;}
      depth=saved_depth;initial=std::move(saved_placement);return;}
    if(u->kind==Kind::Product){std::function<void(size_t)>sequence;
      sequence=[&](size_t at){if(at==u->child.size()){next();return;}
        visit(u->child[at],[&]{sequence(at+1);});};
      sequence(0);return;}

    i8 q=u->prime;if(q>=depth.size())return;auto saved_depth=depth;
    auto saved_placement=initial;auto current=initial.contains(u.get())?
      initial[u.get()]:defaultPlacement(u.get());
    auto prefix=[&](){for(i8 level=u->power;level-->1;){size_t at=q+level-1;
        i8 observed=point.digit(q,depth[q]++);
        if(u->fixed_placement&&current[at]!=observed)return false;
        current[at]=observed;}return true;};
    if(u->fixed_placement){if(!prefix()){depth=saved_depth;initial=saved_placement;return;}
      i8 old=0;do{i8 observed=point.digit(q,depth[q]++);old=q;
        for(i8 i=0;i<q;++i)if(current[i]==observed){old=i;break;}
        if(old==q||depth[q]>=512){depth=saved_depth;initial=saved_placement;return;}
      }while(u->kind==Kind::Arrow&&old==q-1);
      if(old<u->child.size())visit(u->child[old],next);
      depth=saved_depth;initial=std::move(saved_placement);return;}

    //用尽量保留原置换的方式，完成 old->digit 的一个或两个约束。
    auto impose=[&](std::vector<std::pair<i8,i8>>rule){
      std::vector<i8>next(q,q);std::vector<bool>used(q);
      for(auto[old,digit]:rule){if(old>=q||digit>=q||next[old]!=q||used[digit])return false;
        next[old]=digit;used[digit]=true;}
      for(i8 old=0;old<q;++old)if(next[old]==q&&!used[current[old]])
        next[old]=current[old],used[current[old]]=true;
      i8 free=0;for(i8 old=0;old<q;++old)if(next[old]==q){while(used[free])++free;
        next[old]=free;used[free]=true;}
      std::copy(next.begin(),next.end(),current.begin());return true;};
    for(size_t child=0;child<u->child.size()&&answer.size()<limit;++child){
      std::vector<size_t>skip{0};if(u->kind==Kind::Arrow){size_t begin=saved_depth[q]+u->power-1;
        i8 recursive=point.digit(q,begin);size_t run=1;
        while(run<64&&point.digit(q,begin+run)==recursive)++run;
        if(run<64)skip.push_back(run);}
      for(size_t count:skip){depth=saved_depth;initial=saved_placement;
        current=initial.contains(u.get())?initial[u.get()]:defaultPlacement(u.get());
        if(!prefix())continue;
        size_t begin=depth[q];i8 exit=point.digit(q,begin+count);
        std::vector<std::pair<i8,i8>>rule{{(i8)child,exit}};
        if(count)rule.push_back({q-1,point.digit(q,begin)});
        if(!impose(std::move(rule)))continue;
        initial[u.get()]=current;depth[q]+=count+1;visit(u->child[child],next);}
    }
    depth=saved_depth;initial=std::move(saved_placement);};
  visit(root,finish);return answer;
}

/*
一个反例点不应只推动一个代表元变量。沿 AST 反向走到真实 Unit 时，
得到的是若干条合取规则；所有可行路径再作析取。下面的小型 DNF/CSP
求解器同时保存全部反例，允许前序块整体回溯。它只负责找候选；完整性
仍由 CoverageSolver 重放，所以限制路径数或搜索节点数不会进入信任边界。
*/
struct CspLiteral{
  size_t block=0,index=0;const construction_frontend::Term*term=nullptr;i8 digit=0;
};
using CspAlternative=std::vector<CspLiteral>;
struct CspClause{std::vector<CspAlternative>alternative;bool truncated=0;};

CspClause pointPlacementClause(
  const std::vector<construction_frontend::Ptr>&part,
  const regular_lattice::PadicPoint&point,size_t limit=8192,
  bool whole_cylinder=false,bool original_arrows=false){
  using namespace construction_frontend;using Continue=std::function<void()>;
  CspClause answer;std::set<std::vector<std::tuple<size_t,uintptr_t,size_t,unsigned>>>seen;
  std::array<size_t,128>fixed{};for(const auto&[q,word]:point.prefix)
    fixed[q]=word.size();
  for(size_t block=0;block<part.size()&&answer.alternative.size()<limit;++block){
    //不能让源文件最前面的巨块独占截断路径。每个顶层块至少得到同阶
    //配额；否则 CEGIS 只是依次搬动前几个块，永远看不到后面的填洞项。
    size_t remaining_blocks=part.size()-block;
    size_t quota=(limit-answer.alternative.size()+remaining_blocks-1)/remaining_blocks;
    size_t block_limit=answer.alternative.size()+quota;
    std::array<size_t,128>depth{};CspAlternative rule;
    auto impose=[&](const Term*u,size_t index,i8 digit){
      auto standard=defaultPlacement(u);if(index>=standard.size())return false;
      if(u->fixed_placement)return standard[index]==digit;
      if(original_arrows&&u->kind==Kind::Arrow&&index<u->prime){
        if(index==u->prime-1)return digit==u->prime-1;
        if(digit==u->prime-1)return false;
      }
      for(const auto&x:rule)if(x.term==u&&x.index==index)return x.digit==digit;
      if((u->kind==Kind::Split||u->kind==Kind::Arrow)&&index<u->prime)
        for(const auto&x:rule)if(x.term==u&&x.index<u->prime&&x.digit==digit)
          return false;
      rule.push_back({block,index,u,digit});return true;
    };
    auto finish=[&](){if(whole_cylinder)for(size_t q=0;q<depth.size();++q)
        if(depth[q]>fixed[q])return;
      auto key=std::vector<std::tuple<size_t,uintptr_t,size_t,unsigned>>{};
      key.reserve(rule.size());for(const auto&x:rule)key.push_back(
        {x.block,(uintptr_t)x.term,x.index,(unsigned)x.digit});
      std::sort(key.begin(),key.end());if(seen.insert(std::move(key)).second)
        answer.alternative.push_back(rule);
      if(answer.alternative.size()>=block_limit)answer.truncated=true;};
    std::function<void(const Ptr&,const Continue&)>visit;
    visit=[&](const Ptr&u,const Continue&next){if(answer.alternative.size()>=block_limit)return;
      auto saved_depth=depth;size_t saved_rule=rule.size();
      auto restore=[&]{depth=saved_depth;rule.resize(saved_rule);};
      if(u->kind==Kind::Empty||u->kind==Kind::Covered){restore();return;}
      if(u->kind==Kind::Unit){next();restore();return;}
      if(u->kind==Kind::Atom){size_t digit_at=0;i8 n=u->value;bool match=true;
        for(i8 q=2;q<=n/q&&match;++q)if(n%q==0){size_t begin=digit_at;
          while(n%q==0)n/=q,++digit_at;
          for(size_t level=digit_at-begin;level-->0;){if(whole_cylinder&&
              depth[q]>=fixed[q]){match=false;break;}
            match&=impose(u.get(),begin+level,point.digit(q,depth[q]++));}}
        if(match&&n>1){if(whole_cylinder&&depth[n]>=fixed[n])match=false;
          else match=impose(u.get(),digit_at,point.digit(n,depth[n]++));}
        if(match)next();restore();return;}
      if(u->kind==Kind::Sum){for(const auto&v:u->child){restore();visit(v,next);
          if(answer.alternative.size()>=block_limit)break;}restore();return;}
      if(u->kind==Kind::Product){std::function<void(size_t)>sequence;
        sequence=[&](size_t at){if(at==u->child.size()){next();return;}
          visit(u->child[at],[&]{sequence(at+1);});};
        sequence(0);restore();return;}

      i8 q=u->prime;if(q>=depth.size()){restore();return;}
      if(whole_cylinder&&depth[q]+u->power>fixed[q]){restore();return;}
      auto standard=defaultPlacement(u.get());bool prefix=true;
      for(i8 level=u->power;level-->1;){i8 observed=point.digit(q,depth[q]++);
        prefix&=impose(u.get(),q+level-1,observed);}
      if(!prefix){restore();return;}
      auto prefix_depth=depth;size_t prefix_rule=rule.size();
      if(u->fixed_placement){i8 old=0;do{i8 observed=point.digit(q,depth[q]++);old=q;
          for(i8 i=0;i<q;++i)if(standard[i]==observed){old=i;break;}
          if(old==q||depth[q]>=512){restore();return;}
        }while(u->kind==Kind::Arrow&&old==q-1);
        if(old<u->child.size())visit(u->child[old],next);restore();return;}

      for(size_t child=0;child<u->child.size()&&answer.alternative.size()<block_limit;++child){
        std::vector<size_t>skip{0};if(u->kind==Kind::Arrow){size_t begin=prefix_depth[q];
          i8 recursive=point.digit(q,begin);size_t run=1;
          while(run<64&&point.digit(q,begin+run)==recursive)++run;
          if(run<64)skip.push_back(run);}
        for(size_t count:skip){depth=prefix_depth;rule.resize(prefix_rule);
          if(whole_cylinder&&depth[q]+count+1>fixed[q])continue;
          bool match=true;if(count)match=impose(u.get(),q-1,point.digit(q,depth[q]));
          i8 exit=point.digit(q,depth[q]+count);match&=impose(u.get(),child,exit);
          if(!match)continue;depth[q]+=count+1;visit(u->child[child],next);
          if(answer.alternative.size()>=block_limit)break;}}
      restore();
    };
    visit(part[block],finish);
  }
  return answer;
}

struct PlacementCspAudit{
  bool solved=0,limit_reached=0;size_t nodes=0,clauses=0,alternatives=0;
  std::vector<construction_frontend::BranchPlacement>placement;
};

PlacementCspAudit solvePlacementClauses(
  const std::vector<construction_frontend::Ptr>&part,
  const std::vector<CspClause>&clause,
  const std::vector<construction_frontend::BranchPlacement>&seed,
  size_t node_limit=2000000,size_t fixed_prefix=0,bool original_arrows=false){
  using namespace construction_frontend;PlacementCspAudit answer;answer.clauses=clause.size();
  for(const auto&c:clause)answer.alternatives+=c.alternative.size();
  std::vector<std::unordered_map<const Term*,std::vector<size_t>>>cell(part.size());
  size_t cells=0;for(size_t block=0;block<part.size();++block)
    for(const auto*u:placementVariables(part[block])){auto n=defaultPlacement(u).size();
      auto&v=cell[block][u];v.resize(n);for(auto&x:v)x=cells++;}
  std::vector<size_t>parent(cells),rank(cells);std::iota(parent.begin(),parent.end(),0);
  std::function<size_t(size_t)>find=[&](size_t x){while(parent[x]!=x)
      parent[x]=parent[parent[x]],x=parent[x];return x;};
  auto unite=[&](size_t a,size_t b){a=find(a);b=find(b);if(a==b)return;
    if(rank[a]<rank[b])std::swap(a,b);parent[b]=a;if(rank[a]==rank[b])++rank[a];};
  for(size_t block=0;block<part.size();++block)
    for(const auto&[master,slave]:splitArrowLinks(part[block])){
      auto a=cell[block].find(master),b=cell[block].find(slave);
      if(a==cell[block].end()||b==cell[block].end())continue;
      for(i8 old=0;old<master->prime;++old)unite(a->second[old],b->second[old]);
      if(b->second.size()>slave->prime)unite(
        a->second[master->prime-1],b->second[slave->prime]);}
  for(auto&x:parent)x=find(x);std::vector<int16_t>value(cells,-1);
  if(original_arrows)for(size_t block=0;block<part.size();++block)
    for(const auto&[u,ids]:cell[block])if(u->kind==Kind::Arrow){
      auto root=parent[ids[u->prime-1]];
      if(value[root]>=0&&value[root]!=u->prime-1)
        throw std::runtime_error("[placement-csp] 原箭头递归位约束冲突");
      value[root]=u->prime-1;
    }

  //顺序构造中已经验收的块是证书，不再作为后续块的自由变量。把它们
  //直接写进 CSP 根状态，后块只能选择自己的代表元来贴合该固定前缀。
  for(size_t block=0;block<std::min(fixed_prefix,part.size());++block)
    for(const auto*u:placementVariables(part[block])){auto at=seed[block].find(u);
      const auto&p=at==seed[block].end()?defaultPlacement(u):at->second;
      const auto&id=cell[block].at(u);for(size_t i=0;i<id.size();++i){size_t root=parent[id[i]];
        if(value[root]<0)value[root]=p[i];else if(value[root]!=p[i])
          throw std::runtime_error("[placement-csp] 固定前缀中的链接置换不一致");}}

  auto rootOf=[&](const CspLiteral&x)->size_t{
    auto at=cell[x.block].find(x.term);if(at==cell[x.block].end()||x.index>=at->second.size())
      throw std::runtime_error("[placement-csp] 反例路径引用了非变量");
    return parent[at->second[x.index]];};
  auto compatible=[&](const CspAlternative&a,const std::vector<int16_t>&state,
      bool*satisfied=nullptr){
    std::unordered_map<size_t,i8>staged;bool full=true;
    for(const auto&x:a){size_t root=rootOf(x);if(state[root]>=0){
        if(state[root]!=x.digit)return false;continue;}
      full=false;if(auto at=staged.find(root);at!=staged.end()){
        if(at->second!=x.digit)return false;continue;}
      if((x.term->kind==Kind::Split||x.term->kind==Kind::Arrow)&&x.index<x.term->prime){
        const auto&v=cell[x.block].at(x.term);for(i8 old=0;old<x.term->prime;++old){
          size_t other=parent[v[old]];if(other==root)continue;
          if(state[other]==x.digit)return false;
          if(auto at=staged.find(other);at!=staged.end()&&at->second==x.digit)return false;}}
      staged[root]=x.digit;}
    if(satisfied)*satisfied=full;return true;};
  auto impose=[&](const CspAlternative&a,std::vector<int16_t>&state,
      std::vector<size_t>&trail){
    for(const auto&x:a){size_t root=rootOf(x);if(state[root]<0)
      state[root]=x.digit,trail.push_back(root);}};
  auto seedDigit=[&](const CspLiteral&x){auto at=seed[x.block].find(x.term);
    const auto&p=at==seed[x.block].end()?defaultPlacement(x.term):at->second;
    return x.index<p.size()&&p[x.index]==x.digit;};
  //上一轮的完整置换已经满足旧反例。未赋值格继续沿用 seed，因此只要
  //某个析取支在“当前约束 + seed 补全”下成立，就不必重新选择它。
  //一旦新约束占用了同一分支，compatible 会使这条捷径自动失效。
  auto seedCompletes=[&](const CspAlternative&a,const std::vector<int16_t>&state){
    for(const auto&x:a){size_t root=rootOf(x);if(state[root]>=0){
        if(state[root]!=x.digit)return false;}
      else if(!seedDigit(x))return false;}return true;};
  auto select=[&](const std::vector<int16_t>&state,size_t&pick,
      std::vector<size_t>&choice){pick=clause.size();choice.clear();
    for(size_t i=0;i<clause.size();++i){bool done=false;std::vector<size_t>possible;
      for(size_t j=0;j<clause[i].alternative.size();++j){bool full=false;
        if(!compatible(clause[i].alternative[j],state,&full))continue;
        if(full||seedCompletes(clause[i].alternative[j],state)){done=true;break;}
        possible.push_back(j);}
      if(done)continue;if(possible.empty())return -1;
      if(pick==clause.size()||possible.size()<choice.size())pick=i,choice=std::move(possible);}
    return pick==clause.size()?1:0;};
  auto order=[&](size_t pick,std::vector<size_t>&choice){
    std::stable_sort(choice.begin(),choice.end(),[&](size_t a,size_t b){auto score=[&](size_t x){
        size_t yes=0;for(const auto&literal:clause[pick].alternative[x])yes+=seedDigit(literal);
        return yes;};return score(a)>score(b);});
  };
  std::atomic<size_t>nodes=0;std::atomic<bool>found=false,limit_reached=false;
  std::mutex solution_mutex;std::vector<int16_t>solution;
  std::function<bool(std::vector<int16_t>&)>search=[&](std::vector<int16_t>&state){
    if(found||limit_reached)return false;
    if(++nodes>node_limit){limit_reached=true;return false;}
    size_t pick;std::vector<size_t>choice;int status=select(state,pick,choice);
    if(status<0)return false;if(status>0){bool expected=false;
      if(found.compare_exchange_strong(expected,true)){std::lock_guard lock(solution_mutex);
        solution=state;}return true;}
    order(pick,choice);
    for(size_t at:choice){std::vector<size_t>trail;
      impose(clause[pick].alternative[at],state,trail);
      if(search(state))return true;for(size_t root:trail)state[root]=-1;
      if(found||limit_reached)return false;}return false;};

  //最外层各析取支完全独立；这是最粗且收益最大的并行层。内部仍保持
  //小而确定的深度优先搜索，避免为每个递归节点创建线程。
  size_t root_pick;std::vector<size_t>root_choice;int root_status=
    select(value,root_pick,root_choice);
  if(root_status>0)solution=value,found=true;
  else if(root_status==0){order(root_pick,root_choice);nodes=1;
    parallelTeam().run(root_choice.size(),[&](size_t at){if(found||limit_reached)return;
      auto state=value;std::vector<size_t>trail;
      impose(clause[root_pick].alternative[root_choice[at]],state,trail);search(state);});}
  answer.nodes=nodes;answer.limit_reached=limit_reached;
  if(!found)return answer;value=std::move(solution);

  answer.solved=true;answer.placement.resize(part.size());
  for(size_t block=0;block<part.size();++block)
    for(const auto*u:placementVariables(part[block])){auto found=seed[block].find(u);
      auto p=found==seed[block].end()?defaultPlacement(u):found->second;
      const auto&id=cell[block].at(u);
      if(u->kind==Kind::Split||u->kind==Kind::Arrow){std::vector<bool>used(u->prime);
        for(i8 old=0;old<u->prime;++old){int16_t x=value[parent[id[old]]];
          if(x>=0)p[old]=(i8)x,used[x]=true;else p[old]=u->prime;}
        for(i8 old=0;old<u->prime;++old)if(p[old]==u->prime&&
            found!=seed[block].end()&&found->second[old]<u->prime&&
            !used[found->second[old]])p[old]=found->second[old],used[p[old]]=true;
        i8 free=0;for(i8 old=0;old<u->prime;++old)if(p[old]==u->prime){
          while(used[free])++free;p[old]=free;used[free]=true;}}
      for(size_t i=u->kind==Kind::Split||u->kind==Kind::Arrow?u->prime:0;i<p.size();++i)
        if(value[parent[id[i]]]>=0)p[i]=(i8)value[parent[id[i]]];
      answer.placement[block][u]=std::move(p);}
  for(size_t block=0;block<part.size();++block)
    applyPlacementLinks(splitArrowLinks(part[block]),answer.placement[block]);
  return answer;
}

struct WitnessFitAudit{
  bool changed=0;size_t candidates=0,guide=0;long double score=1;size_t owner=SIZE_MAX;
};

struct WitnessFitState{
  size_t known=0;std::vector<size_t>owner;
  std::vector<construction_frontend::BranchPlacement>snapshot;
  std::vector<std::vector<uint8_t>>inside;std::vector<uint16_t>cover;
};

WitnessFitAudit improveWitnessFit(
  const std::vector<construction_frontend::Ptr>&part,size_t block,
  const regular_lattice::PadicPoint&point,
  const std::vector<regular_lattice::PadicPoint>&history,
  std::vector<construction_frontend::BranchPlacement>&placement,
  WitnessFitState&state,size_t per_block=256){
  const auto&pure=pureBlockMask(part);
  std::vector<size_t>owner_order;for(size_t owner=block+1;owner<part.size();++owner)
    if(pure[owner])owner_order.push_back(owner);
  owner_order.push_back(block);
  WitnessFitAudit answer;answer.score=1;
  //保存每个反例落在哪些现有区块中。每轮只增加一个反例，而被接受的
  //候选也只改变一个区块，所以不应反复解释整份历史和整棵森林。
  std::vector<size_t>available;for(size_t owner=0;owner<part.size();++owner)
    if(owner==block||availableBefore(part,owner,block))available.push_back(owner);
  bool reset=state.owner!=available||state.snapshot.size()!=available.size();
  if(!reset)for(size_t slot=0;slot<available.size();++slot)
    if(state.snapshot[slot]!=placement[available[slot]]){reset=true;break;}
  if(reset){state={};state.owner=available;state.snapshot.reserve(available.size());
    state.inside.resize(available.size());for(size_t owner:available)
      state.snapshot.push_back(placement[owner]);}
  std::unordered_map<size_t,size_t>owner_slot;
  for(size_t slot=0;slot<available.size();++slot)owner_slot[available[slot]]=slot;
  size_t old=state.known;for(auto&row:state.inside)row.resize(history.size());
  state.cover.resize(history.size());
  parallelTeam().run(available.size()*(history.size()-old),[&](size_t job){size_t width=
      history.size()-old,slot=job/width,at=old+job%width,owner=available[slot];
    state.inside[slot][at]=construction_frontend::TermPointEvaluator(
      history[at],placement[owner]).contains(part[owner]);});
  for(size_t at=old;at<history.size();++at){uint16_t count=0;
    for(const auto&row:state.inside)count+=row[at];
    state.cover[at]=count;}
  state.known=history.size();size_t baseline=0;
  for(uint16_t count:state.cover)baseline+=count!=0;
  size_t best_owner=0,best_score=baseline;bool have_best=false;
  construction_frontend::BranchPlacement best_placement;
  std::vector<uint8_t>best_inside;
  size_t batch=std::max<size_t>(32,std::thread::hardware_concurrency());
  //每个顶层加项分别取得候选，并在找到满分候选时立刻停止。这样既不会
  //让 Q97 吞掉总配额，也不会在 Q97 已足够时预先展开 Q101,...,Q113。
  for(size_t owner:owner_order){using namespace construction_frontend;
    std::vector<Ptr>summand;std::function<void(const Ptr&)>flatten=[&](const Ptr&u){
      if(u->kind==Kind::Sum)for(const auto&v:u->child)flatten(v);else summand.push_back(u);};
    flatten(part[owner]);auto link=splitArrowLinks(part[owner]);
    for(const auto&term:summand){auto fit=
        pointFittingPlacements(term,point,placement[owner],per_block);
      size_t valid=0;for(auto&p:fit){applyPlacementLinks(link,p);
        if(TermPointEvaluator(point,p).contains(part[owner]))fit[valid++]=std::move(p);}
      fit.resize(valid);answer.candidates+=fit.size();std::vector<size_t>score(fit.size());
      for(size_t begin=0;begin<fit.size()&&best_score<history.size();begin+=batch){
        size_t count=std::min(batch,fit.size()-begin),slot=owner_slot.at(owner);
        std::vector<std::vector<uint8_t>>value(count,
          std::vector<uint8_t>(history.size()));
        parallelTeam().run(count*history.size(),[&](size_t job){size_t local=
            job/history.size(),at=job%history.size(),choice=begin+local;
          value[local][at]=TermPointEvaluator(
            history[at],fit[choice]).contains(part[owner]);});
        for(size_t local=0;local<count;++local){size_t total=0;
          for(size_t at=0;at<history.size();++at)total+=
            state.cover[at]-state.inside[slot][at]+value[local][at]!=0;
          score[begin+local]=total;}
        for(size_t at=begin;at<begin+count;++at)if(score[at]>best_score){
          best_score=score[at];best_owner=owner;best_placement=fit[at];
          best_inside=value[at-begin];have_best=true;}
      }
      if(best_score==history.size())break;
    }
    if(best_score==history.size())break;
  }
  if(have_best&&best_placement!=placement[best_owner]){
    size_t slot=owner_slot.at(best_owner);
    for(size_t at=0;at<history.size();++at)state.cover[at]=(uint16_t)(
      state.cover[at]-state.inside[slot][at]+best_inside[at]);
    state.inside[slot]=std::move(best_inside);placement[best_owner]=best_placement;
    state.snapshot[slot]=std::move(best_placement);
    answer.changed=true;answer.score=history.size()-best_score;}
  return answer;
}

struct JointWitnessFitAudit{
  bool changed=0;size_t candidates=0,exact=0,owner=SIZE_MAX;
  PrefixMassAudit before,after;
};

//一个精确反例往往需要同时改变同一加项路径上的若干代表元。逐变量换位
//在这种“锁”前会停滞；pointFittingPlacements 直接给出能命中反例的整条
//路径，再由 prefix sub 质量裁判是否既保住旧义务、又缩小当前缺口。
JointWitnessFitAudit improveJointWitnessFit(
  const std::vector<construction_frontend::Ptr>&part,size_t block,
  const regular_lattice::PadicPoint&point,
  std::vector<construction_frontend::BranchPlacement>&placement,
  size_t per_summand=64){
  using namespace construction_frontend;struct Candidate{size_t owner=0,changes=0;
    BranchPlacement placement;};
  JointWitnessFitAudit answer;answer.before=answer.after=
    prefixPlacementMass(part,block,placement);
  std::vector<Candidate>candidate;
  for(size_t owner=0;owner<block;++owner){std::vector<Ptr>summand;
    std::function<void(const Ptr&)>flatten=[&](const Ptr&u){if(u->kind==Kind::Sum)
        for(const auto&v:u->child)flatten(v);else summand.push_back(u);};
    flatten(part[owner]);auto link=splitArrowLinks(part[owner]);size_t kept=0;
    for(const auto&term:summand){auto fit=
        pointFittingPlacements(term,point,placement[owner],per_summand);
      for(auto&trial:fit){++answer.candidates;applyPlacementLinks(link,trial);
        if(trial==placement[owner]||
            !TermPointEvaluator(point,trial).contains(part[owner]))continue;
        size_t changes=0;for(const auto&[u,value]:trial){auto old=placement[owner].find(u);
          changes+=old==placement[owner].end()||old->second!=value;}
        candidate.push_back({owner,changes,std::move(trial)});if(++kept>=64)break;}
      if(kept>=64)break;}}
  if(candidate.empty())return answer;
  std::stable_sort(candidate.begin(),candidate.end(),[](const auto&a,const auto&b){
    return a.changes<b.changes;});
  size_t exact=std::min(candidate.size(),std::max<size_t>(
    16,2*std::thread::hardware_concurrency()));answer.exact=exact;
  std::vector<PrefixMassAudit>mass(exact);parallelTeam().run(exact,[&](size_t at){
    auto trial=placement;trial[candidate[at].owner]=candidate[at].placement;
    mass[at]=prefixPlacementMass(part,block,trial);});
  size_t best=SIZE_MAX;for(size_t at=0;at<exact;++at)if(
      mass[at].score+1e-18L<answer.after.score)
    best=at,answer.after=mass[at];
  if(best==SIZE_MAX)return answer;answer.changed=true;answer.owner=candidate[best].owner;
  placement[answer.owner]=std::move(candidate[best].placement);return answer;
}

//最终目标只要求所有真实新增剩余类的并集为满；裸 x 本身不进入并集。
//因此全局 CEGIS 不再把未写出相对子形状的 x 擅自扩大成绝对全集。
WitnessFitAudit improveGlobalWitnessFit(
  const std::vector<construction_frontend::Ptr>&part,
  const regular_lattice::PadicPoint&point,
  const std::vector<regular_lattice::PadicPoint>&history,
  const std::vector<regular_lattice::PadicPoint>&guide,
  std::vector<construction_frontend::BranchPlacement>&placement,
  WitnessFitState&state,size_t per_summand=256,size_t search_salt=0){
  using namespace construction_frontend;WitnessFitAudit answer;answer.score=1;
  std::vector<size_t>owner(part.size());std::iota(owner.begin(),owner.end(),0);
  bool reset=state.owner!=owner||state.snapshot.size()!=owner.size();
  if(!reset)for(size_t i=0;i<owner.size();++i)
    if(state.snapshot[i]!=placement[i]){reset=true;break;}
  if(reset){state={};state.owner=owner;state.snapshot=placement;
    state.inside.resize(owner.size());}
  size_t old=state.known;for(auto&row:state.inside)row.resize(history.size());
  state.cover.resize(history.size());
  parallelTeam().run(owner.size()*(history.size()-old),[&](size_t job){size_t width=
      history.size()-old,block=job/width,at=old+job%width;
    state.inside[block][at]=TermPointEvaluator(
      history[at],placement[block]).contains(part[block]);});
  for(size_t at=old;at<history.size();++at){uint16_t count=0;
    for(const auto&row:state.inside)count+=row[at];
    state.cover[at]=count;}
  state.known=history.size();size_t baseline=0;
  for(uint16_t count:state.cover)baseline+=count!=0;
  //精确反例只固定差集中的一个点。它的已知前缀后面接若干可复现的随机
  //尾，近似同一个反例柱面；只在“同样保住全部精确反例”的候选间破平局。
  //因此 guide 可以影响速度，但绝不会参与最终的真假判定。
  std::vector<std::vector<uint8_t>>guide_inside(part.size(),
    std::vector<uint8_t>(guide.size()));std::vector<uint16_t>guide_cover(guide.size());
  parallelTeam().run(part.size()*guide.size(),[&](size_t job){size_t block=
      job/guide.size(),at=job%guide.size();
    guide_inside[block][at]=TermPointEvaluator(
      guide[at],placement[block]).contains(part[block]);});
  for(size_t at=0;at<guide.size();++at)for(const auto&row:guide_inside)
    guide_cover[at]+=row[at];
  size_t best_owner=0,best_score=baseline,best_guide=0;bool have_best=false;
  BranchPlacement best_placement;std::vector<uint8_t>best_inside;
  size_t batch=std::max<size_t>(32,std::thread::hardware_concurrency());
  //不带 x 的纯新增块不会依赖“此前已覆盖”的相对位置，优先让它们接住
  //当前空缺；这正是 44 中 C44_REPAIR42 一类补洞模块的用途。
  const auto&pure=pureBlockMask(part);std::vector<size_t>block_order;
  for(size_t block=0;block<part.size();++block)if(pure[block])block_order.push_back(block);
  //其余模块轮换起点。若永远从 O31 开始，只要前四块还能被扭到接住
  //新点，后面的论文模块就永远得不到分担空缺的机会。
  for(size_t offset=0;offset<part.size();++offset){size_t block=
      (search_salt+offset)%part.size();if(!pure[block])block_order.push_back(block);}
  bool stop=false;for(size_t block:block_order){
    //一次只改一个块。若某个旧反例在删去本块后仍被别块覆盖，就不可能
    //因本次改动失守；所有候选只需重算下面这个临界子集。胜出候选再完整
    //重放一次，用来更新跨轮缓存。这是等价删减，不是采样近似。
    std::vector<size_t>critical,guide_critical;
    for(size_t at=0;at<history.size();++at)if(
        state.cover[at]-state.inside[block][at]==0)critical.push_back(at);
    for(size_t at=0;at<guide.size();++at)if(
        guide_cover[at]-guide_inside[block][at]==0)guide_critical.push_back(at);
    std::vector<Ptr>summand;std::function<void(const Ptr&)>flatten=[&](const Ptr&u){
      if(u->kind==Kind::Sum)for(const auto&v:u->child)flatten(v);else summand.push_back(u);};
    flatten(part[block]);auto link=splitArrowLinks(part[block]);
    for(const auto&term:summand){auto fit=
        pointFittingPlacements(term,point,placement[block],per_summand);
      size_t valid=0;for(auto&p:fit){applyPlacementLinks(link,p);
        if(TermPointEvaluator(point,p).contains(part[block]))fit[valid++]=std::move(p);}
      fit.resize(valid);answer.candidates+=fit.size();std::vector<size_t>score(fit.size()),
        guide_score(fit.size());bool term_full=false;
      for(size_t begin=0;begin<fit.size();begin+=batch){
        size_t count=std::min(batch,fit.size()-begin);
        std::vector<std::vector<uint8_t>>value(count,
          std::vector<uint8_t>(critical.size())),guide_value(count,
          std::vector<uint8_t>(guide_critical.size()));
        size_t width=critical.size()+guide_critical.size();parallelTeam().run(count*width,
          [&](size_t job){size_t local=job/width,at=job%width,choice=begin+local;
            if(at<critical.size())value[local][at]=TermPointEvaluator(
              history[critical[at]],fit[choice]).contains(part[block]);
            else guide_value[local][at-critical.size()]=TermPointEvaluator(
              guide[guide_critical[at-critical.size()]],fit[choice]).contains(part[block]);});
        for(size_t local=0;local<count;++local){size_t total=history.size();
          for(uint8_t inside:value[local])total-=!inside;
          score[begin+local]=total;size_t guided=guide.size();
          for(uint8_t inside:guide_value[local])guided-=!inside;
          guide_score[begin+local]=guided;term_full|=total==history.size();}
        for(size_t at=begin;at<begin+count;++at)if(score[at]>best_score||
            (score[at]==best_score&&guide_score[at]>best_guide)){
          best_score=score[at];best_guide=guide_score[at];best_owner=block;
          best_placement=fit[at];have_best=true;}
      }
      //一旦这个结构族已经给出满足全部精确反例的候选，就不再展开后面
      //庞大的 q 箭头；但会先比较完本族候选的柱面样本命中率。
      if(term_full){stop=true;break;}
    }
    if(stop)break;
  }
  if(have_best&&best_placement!=placement[best_owner]){best_inside.resize(history.size());
    parallelTeam().run(history.size(),[&](size_t at){best_inside[at]=TermPointEvaluator(
      history[at],best_placement).contains(part[best_owner]);});
    for(size_t at=0;at<history.size();++at)state.cover[at]=(uint16_t)(
      state.cover[at]-state.inside[best_owner][at]+best_inside[at]);
    state.inside[best_owner]=std::move(best_inside);placement[best_owner]=best_placement;
    state.snapshot[best_owner]=std::move(best_placement);answer.changed=true;
    answer.score=history.size()-best_score;answer.guide=best_guide;answer.owner=best_owner;}
  return answer;
}

regular_lattice::Id pointCylinder(regular_lattice::Manager&manager,
  const regular_lattice::PadicPoint&point){
  auto coordinate=point.prefix;std::sort(coordinate.begin(),coordinate.end());
  regular_lattice::Id answer=manager.one();
  //CoverageSolver 的反例一直走到并项为空才停止。因此 prefix 不只是
  //一个采样点：它指定的整个圆柱都在当前余集里。由内向外包回各位，
  //得到可直接交给 ContainmentSolver 的精确圆柱。
  for(auto at=coordinate.rbegin();at!=coordinate.rend();++at){i8 q=at->first;
    for(auto digit=at->second.rbegin();digit!=at->second.rend();++digit){
      std::vector<regular_lattice::Id>child(q,manager.zero());child[*digit]=answer;
      answer=manager.tree(std::to_string((unsigned)q),q,false,q-1,std::move(child));}}
  return answer;
}

struct CylinderFitAudit{
  bool changed=0;size_t candidates=0,states=0,owner=SIZE_MAX;
  size_t point_rejected=0,history_rejected=0,exact_rejected=0;
  double seconds=0,generation_seconds=0,history_seconds=0,
    compilation_seconds=0,solver_seconds=0;
};

CylinderFitAudit improveGlobalCylinderFit(
  const std::vector<construction_frontend::Ptr>&part,
  const regular_lattice::PadicPoint&point,
  const std::vector<regular_lattice::PadicPoint>&cylinder_history,
  const std::vector<regular_lattice::PadicPoint>&history,
  std::vector<construction_frontend::BranchPlacement>&placement,
  IncrementalPlacementAudit&cache,
  size_t per_summand=256,size_t search_salt=0,size_t state_limit=2000000){
  using namespace construction_frontend;auto begin=Clock::now();CylinderFitAudit answer;
  std::vector<std::vector<uint8_t>>inside(part.size(),
    std::vector<uint8_t>(history.size()));std::vector<uint16_t>cover(history.size());
  parallelTeam().run(part.size()*history.size(),[&](size_t job){size_t block=
      job/history.size(),at=job%history.size();inside[block][at]=
      TermPointEvaluator(history[at],placement[block]).contains(part[block]);});
  for(size_t at=0;at<history.size();++at)for(const auto&row:inside)cover[at]+=row[at];

  //紧接在 auditPlacement 之后调用，此时 cache.root 正好是当前 28 块的
  //精确贡献。候选只重编译被改的一块；不再为每个柱面重复建整片 DAG。
  auto&manager=cache.manager;const auto&root=cache.root;
  if(cache.cylinder.size()>cylinder_history.size())
    throw std::runtime_error("[cylinder-fit] 柱面缓存与检查点不同步");
  for(size_t at=cache.cylinder.size();at<cylinder_history.size();++at)
    cache.cylinder.push_back(pointCylinder(manager,cylinder_history[at]));
  auto new_cylinder=pointCylinder(manager,point);
  std::vector<regular_lattice::Id>cylinder=cache.cylinder;
  cylinder.push_back(new_cylinder);
  if(!regular_lattice::containsPoint(manager,new_cylinder,point))
    throw std::runtime_error("[cylinder-fit] 反例圆柱自检失败");
  //各候选的 domain 完全相同，cover 也只改变一项；复用裁判即可复用
  //历史柱面与 27 个旧块的全部余因子和中间状态。
  if(!cache.cylinder_solver){cache.cylinder_solver=
      std::make_unique<regular_lattice::ContainmentSolver>(manager,state_limit);
    cache.cylinder_solver_epoch=cache.cylinder.size();}
  if(cache.cylinder.size()-cache.cylinder_solver_epoch>=32){
    cache.cylinder_solver->clearStates();cache.cylinder_solver_states=0;
    cache.cylinder_solver_epoch=cache.cylinder.size();}
  auto&exact_solver=*cache.cylinder_solver;
  size_t solver_states=cache.cylinder_solver_states;

  const auto&pure=pureBlockMask(part);std::vector<size_t>block_order;
  for(size_t block=0;block<part.size();++block)if(pure[block])block_order.push_back(block);
  for(size_t offset=0;offset<part.size();++offset){size_t block=
      (search_salt+offset)%part.size();if(!pure[block])block_order.push_back(block);}
  for(size_t block:block_order){std::vector<size_t>critical;
    for(size_t at=0;at<history.size();++at)if(
        cover[at]-inside[block][at]==0)critical.push_back(at);
    //同一 block 的精确失败见证不被其余各块覆盖；因此后续候选若仍不由
    //本块覆盖它，必然失败。把裁判反例立即变成廉价的局部点约束。
    std::vector<regular_lattice::PadicPoint>exact_cut;
    std::vector<Ptr>summand;std::function<void(const Ptr&)>flatten=[&](const Ptr&u){
      if(u->kind==Kind::Sum)for(const auto&v:u->child)flatten(v);else summand.push_back(u);};
    flatten(part[block]);auto link=splitArrowLinks(part[block]);
    for(const auto&term:summand){auto generated=Clock::now();auto fit=
        pointFittingPlacements(term,point,placement[block],per_summand);
      answer.generation_seconds+=seconds(generated);
      for(auto&candidate:fit){++answer.candidates;applyPlacementLinks(link,candidate);
        if(candidate==placement[block]||
            !TermPointEvaluator(point,candidate).contains(part[block])){
          ++answer.point_rejected;continue;}
        auto history_begin=Clock::now();
        bool keeps_history=true;for(size_t at:critical)if(
            !TermPointEvaluator(history[at],candidate).contains(part[block])){
          keeps_history=false;break;}
        if(keeps_history)for(const auto&cut:exact_cut)if(
            !TermPointEvaluator(cut,candidate).contains(part[block])){
          keeps_history=false;break;}
        answer.history_seconds+=seconds(history_begin);
        if(!keeps_history){++answer.history_rejected;continue;}
        //候选通常只改变反例路径上的几个变量。把这些变量的全部祖先标脏，
        //latticeMemo 便能直接复用其余子树；对 44 的大型 REPAIR42 块，
        //这就是 A+B 中只替换 B、保留 A 的精确 plus/sub 更新。
        std::unordered_set<const Term*>dirty;std::vector<const Term*>queue;
        for(const auto&[u,value]:candidate){auto old=placement[block].find(u);
          if(old==placement[block].end()||old->second!=value)
            if(dirty.insert(u).second)queue.push_back(u);}
        for(size_t at=0;at<queue.size();++at)if(auto parent=
            cache.parent[block].find(queue[at]);parent!=cache.parent[block].end())
          for(const auto*u:parent->second)if(dirty.insert(u).second)queue.push_back(u);
        auto compilation_begin=Clock::now();LatticeMemo memo;auto candidate_root=latticeMemo(part[block],manager,
          LatticeView::Contribution,memo,&candidate,&cache.memo[block],&dirty);
        answer.compilation_seconds+=seconds(compilation_begin);
        auto cover_root=root;cover_root[block]=candidate_root;
        auto solver_begin=Clock::now();auto exact=
          exact_solver.audit(cylinder,cover_root,false);
        answer.solver_seconds+=seconds(solver_begin);
        answer.states+=exact.states-solver_states;solver_states=exact.states;
        cache.cylinder_solver_states=solver_states;
        if(!exact.contained){++answer.exact_rejected;
          exact_cut.push_back(std::move(exact.witness));continue;}
        placement[block]=std::move(candidate);answer.changed=true;answer.owner=block;
        answer.seconds=seconds(begin);return answer;}
    }
  }
  answer.seconds=seconds(begin);return answer;
}

NakedAlignment alignNakedCoveredCylinder(
  const std::vector<construction_frontend::Ptr>&part,size_t block,
  const construction_frontend::Term*target,
  std::vector<construction_frontend::BranchPlacement>&placement){
  using construction_frontend::Kind;
  std::vector<std::pair<const construction_frontend::Term*,i8>>ancestor,path;
  std::function<bool(const construction_frontend::Ptr&)>find=[&](const auto&u){
    if(u.get()==target){ancestor=path;return true;}
    for(size_t i=0;i<u->child.size();++i){bool branch=
        u->kind==Kind::Split||u->kind==Kind::Arrow;
      if(branch)path.push_back({u.get(),(i8)i});
      if(find(u->child[i]))return true;
      if(branch)path.pop_back();}
    return false;};
  if(!find(part[block])||ancestor.empty())return {};
  for(const auto&[u,old]:ancestor){(void)old;if(u->fixed_placement)return {};}
  std::vector<i8>current(ancestor.size()),choice(ancestor.size());
  for(size_t i=0;i<ancestor.size();++i){auto [u,old]=ancestor[i];
    if(!placement[block].contains(u))placement[block][u]=
      construction_frontend::defaultPlacement(u);
    current[i]=placement[block][u][old];}
  std::vector<std::vector<i8>>candidate;
  std::function<void(size_t)>enumerate=[&](size_t at){if(at==ancestor.size()){
      candidate.push_back(choice);return;}auto[u,old]=ancestor[at];(void)old;
    for(i8 digit=0;digit<u->prime;++digit)choice[at]=digit,enumerate(at+1);};
  enumerate(0);std::vector<long double>score(candidate.size());
  parallelTeam().run(candidate.size(),[&](size_t at){auto trial=placement;
    for(size_t i=0;i<ancestor.size();++i){auto[u,old]=ancestor[i];auto&p=trial[block][u];
      auto other=std::find(p.begin(),p.begin()+u->prime,candidate[at][i]);
      if(other==p.begin()+u->prime)throw std::runtime_error("柱面对齐遇到非法置换");
      std::iter_swap(p.begin()+old,other);}
    applyPlacementLinks(splitArrowLinks(part[block]),trial[block]);
    score[at]=obligationPlacementMass(part,block,trial);});
  NakedAlignment answer;answer.candidates=candidate.size();
  long double initial_mass=nakedCylinderMass(part,block,target,placement);
  long double initial_score=obligationPlacementMass(part,block,placement);
  answer.mass=initial_mass;answer.score=initial_score;size_t best=0;
  //ContainmentMassSolver 解递归状态方程时，同一有理测度在
  //不同 DAG 展开顺序下可有 1e-14 量级的舍入差；它不是真的改进。
  constexpr long double epsilon=1e-12L;
  for(size_t i=0;i<candidate.size();++i)if(score[i]+epsilon<answer.score)
    answer.score=score[i],best=i;
  //路径联动只接受总 sub 真正下降；单个 x 的等价换位留给
  //反例拟合器处理，否则对称兄弟会在相同总测度上往返。
  answer.changed=candidate[best]!=current&&score[best]+epsilon<initial_score;
  if(answer.changed)for(size_t i=0;i<ancestor.size();++i){auto[u,old]=ancestor[i];
    auto&p=placement[block][u];auto other=
      std::find(p.begin(),p.begin()+u->prime,candidate[best][i]);
    if(other==p.begin()+u->prime)throw std::runtime_error("柱面对齐遇到非法置换");
    std::iter_swap(p.begin()+old,other);}
  applyPlacementLinks(splitArrowLinks(part[block]),placement[block]);
  answer.mass=nakedCylinderMass(part,block,target,placement);
  answer.full=answer.mass<=1e-18L;
  return answer;
}

struct NakedPriorAudit{
  bool solved=0,aligned=0;size_t cylinders=0,candidates=0,allowed=0,zero=0;
  size_t minimum=std::numeric_limits<size_t>::max(),maximum=0;
  std::vector<size_t>per_cylinder;
};

/*
x 的本意是“这个圆柱在此前已经被覆盖”。与把所有代表元当作
无结构变量的局部搜索相比，先为每个 x 列出可以落入既有覆盖的
祖先分支组合，再只解各分裂处的单射约束。对 x{H}，H 内部的
代表元也是这个约束的一部分；否则“在某个模 4 类内”仍会被当成
可以在每次局部改进时独立漂移的注释。这正是 c 记号所省略的人类
宏观步骤，也避免了一个 x 对齐后又被另一个 x 推走。
*/
NakedPriorAudit solveNakedFromPrior(
  const std::vector<construction_frontend::Ptr>&part,size_t block,
  const std::vector<const construction_frontend::Term*>&target,
  std::vector<construction_frontend::BranchPlacement>&placement,
  size_t state_limit=200000,bool include_current=false,bool progress=true,
  bool stop_on_zero=false){
  using Term=construction_frontend::Term;using Key=std::pair<const Term*,i8>;
  struct TypeVariable{const Term*term=nullptr,*key_term=nullptr;size_t begin=0;
    bool shared=0;std::vector<std::vector<i8>>option;};
  struct Constraint{std::vector<Key>key;size_t ancestors=0;
    std::vector<TypeVariable>type_variable;std::vector<std::vector<i8>>allowed;
    //allowed 是投影后的全局列；witness 保存其第一条完整候选，以便最终
    //把只属于这个证明注解的私有代表元也写回 placement。
    std::vector<std::vector<i8>>witness;};
  NakedPriorAudit answer;answer.cylinders=target.size();
  //within(A,H) 中所有 x{H} 共用同一环境代表元。按具名引用
  //和 H 内的变量序号建立逻辑 master；实际 AST 出现仍各自保留，
  //以便证书能按出现路径完整重放。
  std::map<std::pair<std::string,size_t>,const Term*>binding_master;
  std::unordered_map<const Term*,std::vector<const Term*>>binding_member;
  //x{=$A} 不是“再找一个与 A 同形的代表元”，而是把此前已经出现的
  //那一份 A 原样复制到当前黑格。prototype 在 AST 复制后仍指向同一个
  //定义节点，故可沿它找到真实贡献中的 source，并逐节点绑定代表元。
  struct ExactSource{size_t owner=0;const Term*term=nullptr;};
  std::unordered_map<const Term*,std::vector<ExactSource>>source_by_prototype;
  std::function<void(size_t,const construction_frontend::Ptr&)>collect_source=
      [&](size_t owner,const auto&u){
    if(u->kind==construction_frontend::Kind::Covered)return;
    source_by_prototype[u->prototype].push_back({owner,u.get()});
    for(const auto&v:u->child)collect_source(owner,v);};
  for(size_t owner=0;owner<=block;++owner)collect_source(owner,part[owner]);
  std::unordered_map<const Term*,ExactSource>exact_master;
  std::function<bool(const Term*,const Term*)>same_prototype_tree=
      [&](const Term*a,const Term*b){
    if(a->prototype!=b->prototype||a->child.size()!=b->child.size())return false;
    for(size_t i=0;i<a->child.size();++i)
      if(!same_prototype_tree(a->child[i].get(),b->child[i].get()))return false;
    return true;};
  std::function<void(ExactSource,const Term*)>bind_exact=[&](ExactSource source,
      const Term*proof){
    if(source.term->prototype!=proof->prototype||
        source.term->child.size()!=proof->child.size())
      throw std::runtime_error("[symbolic-x] 精确复制的 prototype 不一致");
    exact_master[proof]=source;
    if(source.owner==block){auto&member=binding_member[source.term];
      if(std::find(member.begin(),member.end(),proof)==member.end())member.push_back(proof);}
    for(size_t i=0;i<source.term->child.size();++i)
      bind_exact({source.owner,source.term->child[i].get()},proof->child[i].get());};
  for(const auto*u:construction_frontend::placementVariables(part[block]))
    if(!placement[block].contains(u))placement[block][u]=
      construction_frontend::defaultPlacement(u);
  applyPlacementLinks(splitArrowLinks(part[block]),placement[block]);

  std::vector<Constraint>constraint;constraint.reserve(target.size());
  //录入一个圆柱后立即检查当前前缀。论文图通常只有“某一对 x 实为
  //不同子形状”这一类最早冲突；若等 69 个圆柱全部枚举完才回报，后面
  //深层 13/11/7/5 的候选工作就全浪费了。
  auto solvePrefix=[&](size_t limit,std::map<Key,i8>*solution=nullptr,
      std::vector<size_t>*row_solution=nullptr,
      const std::map<Key,i8>*seed=nullptr){
    std::map<Key,i8>assigned=seed?*seed:std::map<Key,i8>{};
    std::vector<bool>done(limit);
    std::vector<size_t>selected(limit,SIZE_MAX);
    auto compatible=[&](const Constraint&c,const std::vector<i8>&row){
      for(size_t i=0;i<c.key.size();++i){auto old=assigned.find(c.key[i]);
        if(old!=assigned.end()){if(old->second!=row[i])return false;continue;}
        bool injective=(c.key[i].first->kind==construction_frontend::Kind::Split||
          c.key[i].first->kind==construction_frontend::Kind::Arrow)&&
          c.key[i].second<c.key[i].first->prime;
        if(injective)for(const auto&[key,digit]:assigned)
          if(key.first==c.key[i].first&&key.second<key.first->prime&&
              key.second!=c.key[i].second&&digit==row[i])return false;
        if(injective)for(size_t j=0;j<i;++j)if(c.key[j].first==c.key[i].first&&
            c.key[j].second<c.key[j].first->prime&&
            c.key[j].second!=c.key[i].second&&row[j]==row[i])return false;}
      return true;};
    std::function<bool(size_t)>search=[&](size_t depth){if(depth==limit)return true;
      size_t pick=limit,fewest=std::numeric_limits<size_t>::max();
      for(size_t i=0;i<limit;++i)if(!done[i]){size_t count=0;
        for(const auto&row:constraint[i].allowed)count+=compatible(constraint[i],row);
        if(!count)return false;if(count<fewest)fewest=count,pick=i;}
      done[pick]=true;const auto&c=constraint[pick];
      for(size_t row_at=0;row_at<c.allowed.size();++row_at){const auto&row=c.allowed[row_at];
        if(!compatible(c,row))continue;selected[pick]=row_at;
        std::vector<Key>fresh;for(size_t i=0;i<c.key.size();++i)
          if(!assigned.contains(c.key[i]))assigned[c.key[i]]=row[i],fresh.push_back(c.key[i]);
        if(search(depth+1))return true;
        for(const auto&key:fresh)assigned.erase(key);}
      done[pick]=false;return false;};
    bool ok=search(0);if(ok&&solution)*solution=std::move(assigned);
    if(ok&&row_solution)*row_solution=std::move(selected);return ok;};
  auto applySolution=[&](const std::map<Key,i8>&assigned,
      const std::vector<size_t>&selected,size_t limit){
    std::set<const Term*>touched;for(const auto&[key,digit]:assigned)(void)digit,
      touched.insert(key.first);
    for(const auto*u:touched){auto old=placement[block][u],next=old;
      if(u->kind==construction_frontend::Kind::Split||
          u->kind==construction_frontend::Kind::Arrow){
        std::fill(next.begin(),next.begin()+u->prime,u->prime);
        std::vector<bool>used(u->prime);for(const auto&[key,digit]:assigned)
          if(key.first==u&&key.second<u->prime)next[key.second]=digit,used[digit]=true;
        for(i8 child=0;child<u->prime;++child)if(next[child]==u->prime&&
            old[child]<u->prime&&!used[old[child]])
          next[child]=old[child],used[old[child]]=true;
        i8 free=0;for(i8 child=0;child<u->prime;++child)if(next[child]==u->prime){
          while(used[free])++free;next[child]=free;used[free]=true;}}
      for(const auto&[key,digit]:assigned)if(key.first==u&&key.second>=u->prime)
        next[key.second]=digit;
      if(auto group=binding_member.find(u);group!=binding_member.end())
        for(const auto*member:group->second)placement[block][member]=next;
      else placement[block][u]=std::move(next);}
    for(size_t i=0;i<limit;++i){const auto&c=constraint[i];
      if(i>=selected.size()||selected[i]>=c.witness.size())
        throw std::runtime_error("[symbolic-x] CSP 私有见证编号越界");
      const auto&full=c.witness[selected[i]];for(const auto&v:c.type_variable)if(!v.shared){
        auto&p=placement[block][v.term];for(size_t j=0;j<p.size();++j)p[j]=full[v.begin+j];}}
    applyPlacementLinks(splitArrowLinks(part[block]),placement[block]);};
  for(size_t target_at=0;target_at<target.size();++target_at){const auto*x=target[target_at];
    Constraint c;c.key=coveredAncestors(part[block],x);
    if(c.key.empty())return answer;
    c.ancestors=c.key.size();
    //fixed_placement 节点不是搜索变量，因此 placementVariables 不会列出它；
    //但裸洞的祖先路径仍会经过它。补入标准置换，避免后面用 operator[]
    //得到空 vector，并明确记录“这个祖先不能移动”的实际分支。
    for(const auto&[u,old]:c.key){(void)old;
      if(!placement[block].contains(u))placement[block][u]=
        construction_frontend::defaultPlacement(u);}
    //x{H} 还要选定 H 本身的代表元。数字原子可完整枚举；
    //小分裂枚举可区分的全部排列，大分裂则用单次换位邻域。
    //候选枚举只负责导航；是否成功仍由后面的 exact 包含式裁决。
    bool compound_proof=false;
    if(!x->child.empty()){
      if(x->exact_copy){auto found=source_by_prototype.find(x->child.front()->prototype);
        if(found==source_by_prototype.end()||found->second.empty())
          throw std::runtime_error("[symbolic-x] x{=$A} 找不到此前出现的 A");
        auto source=std::find_if(found->second.rbegin(),found->second.rend(),
          [&](const ExactSource&candidate){return same_prototype_tree(
            candidate.term,x->child.front().get());});
        if(source==found->second.rend())
          throw std::runtime_error("[symbolic-x] x{=$A} 找不到完整同形的既有 A");
        bind_exact(*source,x->child.front().get());
        //内部代表元不是一组新变量：它们始终逐节点跟随 source。这里只把
        //当前值同步过去供包含式编译，CSP 只选择复制件的外层落点。
        for(const auto*u:construction_frontend::placementVariables(x->child.front())){
          auto master=exact_master.find(u);if(master==exact_master.end())
            throw std::runtime_error("[symbolic-x] 精确复制漏掉代表元变量");
          auto&source=master->second;auto at=placement[source.owner].find(source.term);
          placement[block][u]=at==placement[source.owner].end()?
            construction_frontend::defaultPlacement(source.term):at->second;}}
      auto proof_variable=construction_frontend::placementVariables(x->child.front());
      compound_proof=proof_variable.size()>1;
      size_t type_at=0;for(const auto*u:proof_variable){
      if(x->exact_copy){++type_at;continue;}
      if(!placement[block].contains(u))placement[block][u]=
        construction_frontend::defaultPlacement(u);
      TypeVariable variable;variable.term=u;variable.key_term=u;variable.begin=c.key.size();
      if(x->bound_reference&&!x->reference.empty()){
        auto key=std::pair{x->reference,type_at};auto[at,inserted]=
          binding_master.emplace(std::move(key),u);
        variable.key_term=at->second;auto&member=binding_member[variable.key_term];
        if(std::find(member.begin(),member.end(),u)==member.end())member.push_back(u);
        variable.shared=1;}
      if(compound_proof&&!variable.shared)
        variable.option={placement[block][u]};
      else if(!variable.option.empty()){}
      else if(u->kind==construction_frontend::Kind::Atom)
        variable.option=construction_frontend::atomOptions(u);
      else if(u->prime<=8&&!compound_proof)
        variable.option=construction_frontend::branchOptions(u,false).first;
      else variable.option=localPlacementOptions(u,placement[block][u]);
      size_t width=placement[block][u].size();
      for(auto&option:variable.option)if(option.size()<width){
        auto completed=placement[block][u];
        std::copy(option.begin(),option.end(),completed.begin());option=std::move(completed);}
      for(size_t index=0;index<width;++index)c.key.push_back({variable.key_term,(i8)index});
      c.type_variable.push_back(std::move(variable));++type_at;}}
    for(const auto*u:earlierOccurrenceVariables(part[block],x)){
      if(!placement[block].contains(u))placement[block][u]=
        construction_frontend::defaultPlacement(u);
      TypeVariable dependency;dependency.term=dependency.key_term=u;
      dependency.begin=c.key.size();dependency.shared=1;
      dependency.option={placement[block][u]};
      for(size_t index=0;index<placement[block][u].size();++index)
        c.key.push_back({u,(i8)index});
      c.type_variable.push_back(std::move(dependency));}
    //每个裸洞使用自己的格管理器。候选会采用不同代表元，若把所有洞的
    //临时 DAG 永久堆在同一管理器里，节点只增不减，几十个洞后会耗尽内存。
    regular_lattice::Manager manager;regular_lattice::Id prior=manager.zero();
    for(size_t i=0;i<block;++i){construction_frontend::LatticeMemo memo;
      auto contribution=construction_frontend::latticeMemo(part[i],manager,
        construction_frontend::LatticeView::Contribution,memo,&placement[i]);
      prior=manager.unite({prior,contribution});}
    size_t combinations=1;for(size_t i=0;i<c.ancestors;++i){auto[u,old]=c.key[i];(void)old;
      if(!u->fixed_placement&&combinations<=std::numeric_limits<size_t>::max()/u->prime)
        combinations*=u->prime;}
    for(const auto&v:c.type_variable)if(!v.option.empty()&&
        combinations<=std::numeric_limits<size_t>::max()/v.option.size())
      combinations*=v.option.size();
    if(progress)std::cout<<"      symbolic-x "<<target_at+1<<'/'<<target.size()
      <<" ancestors="<<c.key.size()<<" choices="<<combinations<<std::flush;
    //后来的黑格只要与已录入前缀共享了某个分支节点，就先做
    //一次廉价的“前缀是否仍可延拓”检查。例如 within 的共同 4·5
    //环境与顶层 19 分支会把数万个枚举压成几百个真正不同的
    //组合；无需对已经违反 Hall 条件的组合再跑格包含式。
    std::set<const Term*>prefix_term;for(const auto&old:constraint)
      for(const auto&key:old.key)prefix_term.insert(key.first);
    std::map<std::vector<i8>,bool>prefix_cache;
    std::vector<i8>choice(c.key.size());bool with_current=false,type_satisfied=false;
    bool shared_type=std::any_of(c.type_variable.begin(),c.type_variable.end(),
      [](const auto&v){return v.shared&&v.option.size()>1;});
    auto prefixSupported=[&](const std::vector<i8>&candidate){
      if(prefix_term.empty())return true;
      std::map<Key,i8>seed;std::vector<i8>signature;bool consistent=true;
      for(size_t i=0;i<c.key.size();++i)if(prefix_term.contains(c.key[i].first)){
        auto[at,inserted]=seed.emplace(c.key[i],candidate[i]);
        if(!inserted&&at->second!=candidate[i]){consistent=false;break;}
        signature.push_back(candidate[i]);}
      if(!consistent)return false;
      if(auto old=prefix_cache.find(signature);old!=prefix_cache.end())return old->second;
      //这里只做弧一致性：每个旧圆柱至少有一行支持 seed。
      //把整个前缀 CSP 对每个候选重解一次会得不偿失；联合
      //一致性在当前圆柱录入后只检查一次。
      bool extendible=true;for(const auto&old_constraint:constraint){
        bool supported=false;for(const auto&row:old_constraint.allowed){
          bool compatible=true;for(size_t i=0;i<old_constraint.key.size();++i){
            const auto&key=old_constraint.key[i];auto exact=seed.find(key);
            if(exact!=seed.end()&&exact->second!=row[i]){compatible=false;break;}
            const Term*u=key.first;if(u->kind!=construction_frontend::Kind::Split&&
                u->kind!=construction_frontend::Kind::Arrow)continue;
            if(key.second>=u->prime)continue;for(const auto&[seed_key,digit]:seed)
              if(seed_key.first==u&&seed_key.second<u->prime&&
                  seed_key.second!=key.second&&digit==row[i]){
                compatible=false;break;}
            if(!compatible)break;}
          if(compatible){supported=true;break;}}
        if(!supported){extendible=false;break;}}
      prefix_cache.emplace(std::move(signature),extendible);return extendible;};
    //within 共享环境的候选互不写入同一个 placement，可以安全
    //按等价组合并行做格包含。私有证明代表元仍使用下面的顺序
    //短路，保留“找到第一个见证就停”的剪枝。
    bool parallel_candidates=combinations>=512&&std::all_of(
      c.type_variable.begin(),c.type_variable.end(),[](const auto&v){return v.shared;});
    std::vector<std::vector<i8>>candidate_choice;
    std::function<void(size_t)>enumerate_type;
    std::function<void(size_t)>enumerate=[&](size_t at){if(at<c.ancestors){
        auto[u,old]=c.key[at];if(u->fixed_placement){auto found=placement[block].find(u);
          const auto&p=found==placement[block].end()?
            construction_frontend::defaultPlacement(u):found->second;
          choice[at]=p[old];enumerate(at+1);return;}
        for(i8 digit=0;digit<u->prime;++digit)choice[at]=digit,enumerate(at+1);
        return;}type_satisfied=false;enumerate_type(0);};
    enumerate_type=[&](size_t at){if(at<c.type_variable.size()){
        const auto&v=c.type_variable[at];for(const auto&option:v.option){
          for(size_t i=0;i<option.size();++i)choice[v.begin+i]=option[i];
          enumerate_type(at+1);if(type_satisfied&&!shared_type)break;}return;}
      if(!prefixSupported(choice))return;
      if(parallel_candidates){candidate_choice.push_back(choice);return;}
      ++answer.candidates;auto trial=placement[block];
      for(size_t i=0;i<c.ancestors;++i){auto[u,old]=c.key[i];auto&p=trial[u];
        auto found=std::find(p.begin(),p.begin()+u->prime,choice[i]);
        if(found==p.begin()+u->prime)return;
        std::iter_swap(p.begin()+old,found);}
      for(const auto&v:c.type_variable){auto&p=trial[v.term];
        for(size_t i=0;i<p.size();++i)p[i]=choice[v.begin+i];}
      applyPlacementLinks(splitArrowLinks(part[block]),trial);
      //只限制祖先会漏掉 A·x·B 中的 A、B，产生远强于论文的义务。
      //直接重建这个 x 的完整 occurrence lattice，再检查它是否包含于
      //前序覆盖与同一表达式中严格位于它左侧的兄弟项。
      auto promised=coveredOccurrenceLattice(part[block],x,manager,trial);
      auto available=manager.unite({prior,earlierOccurrenceLattice(
        part[block],x,manager,trial)});if(with_current){construction_frontend::LatticeMemo memo;
        available=manager.unite({available,construction_frontend::latticeMemo(
          part[block],manager,construction_frontend::LatticeView::Contribution,
          memo,&trial)});}
      regular_lattice::ContainmentSolver solver(manager,state_limit);
      //这里枚举成千上万个候选，只消费真假，不消费失败见证；最终逐块
      //审计仍以 self_check=true 独立重放完整反例。
      bool full=solver.audit({promised},{available},false).contained;
      if(full)c.allowed.push_back(choice),type_satisfied=true;
    };
    enumerate(0);
    auto evaluateParallel=[&]{if(!parallel_candidates||candidate_choice.empty())return;
      answer.candidates+=candidate_choice.size();std::vector<unsigned char>full(
        candidate_choice.size());size_t workers=std::min(candidate_choice.size(),
          std::max<size_t>(1,std::thread::hardware_concurrency()));
      auto links=splitArrowLinks(part[block]);parallelTeam().run(workers,[&](size_t worker){
        regular_lattice::Manager local_manager;auto local_prior=local_manager.zero();
        for(size_t i=0;i<block;++i){construction_frontend::LatticeMemo memo;
          auto contribution=construction_frontend::latticeMemo(part[i],local_manager,
            construction_frontend::LatticeView::Contribution,memo,&placement[i]);
          local_prior=local_manager.unite({local_prior,contribution});}
        for(size_t at=worker;at<candidate_choice.size();at+=workers){const auto&row=
            candidate_choice[at];auto trial=placement[block];bool valid=true;
          for(size_t i=0;i<c.ancestors;++i){auto[u,old]=c.key[i];auto&p=trial[u];
            auto found=std::find(p.begin(),p.begin()+u->prime,row[i]);
            if(found==p.begin()+u->prime){valid=false;break;}
            std::iter_swap(p.begin()+old,found);}
          if(!valid)continue;for(const auto&v:c.type_variable){auto&p=trial[v.term];
            for(size_t i=0;i<p.size();++i)p[i]=row[v.begin+i];}
          applyPlacementLinks(links,trial);auto promised=coveredOccurrenceLattice(
            part[block],x,local_manager,trial);auto available=local_manager.unite({
              local_prior,earlierOccurrenceLattice(part[block],x,local_manager,trial)});
          if(with_current){construction_frontend::LatticeMemo memo;available=
            local_manager.unite({available,construction_frontend::latticeMemo(part[block],
              local_manager,construction_frontend::LatticeView::Contribution,memo,&trial)});}
          regular_lattice::ContainmentSolver solver(local_manager,state_limit);
          full[at]=solver.audit({promised},{available},false).contained;}});
      for(size_t at=0;at<candidate_choice.size();++at)if(full[at])
        c.allowed.push_back(std::move(candidate_choice[at]));
      type_satisfied=!c.allowed.empty();candidate_choice.clear();};
    evaluateParallel();
    if(c.allowed.size()<4&&compound_proof&&!shared_type&&!c.type_variable.empty()){
      if(progress)std::cout<<" +local-type"<<std::flush;
      for(auto&v:c.type_variable){if(v.shared)continue;
        if(v.term->kind==construction_frontend::Kind::Atom)
          v.option=construction_frontend::atomOptions(v.term);
        else v.option=localPlacementOptions(v.term,placement[block][v.term]);
        size_t width=placement[block][v.term].size();for(auto&option:v.option)
          if(option.size()<width){auto completed=placement[block][v.term];
            std::copy(option.begin(),option.end(),completed.begin());option=std::move(completed);}}
      enumerate(0);}
    //“此前块”是论文中 x 的通常含义，也是更强、更便宜的检查；只有它
    //确实无解时，才允许同一顶层块里的真实兄弟项补充见证。
    if(c.allowed.empty()&&include_current){with_current=true;
      if(progress)std::cout<<" +current"<<std::flush;enumerate(0);evaluateParallel();}
    //普通 x{$H} 的 H 只给当前黑点提供形状，其中的代表元不会与别的
    //黑点共享。把这些私有列从 CSP 中投影掉；否则同一个外层落点会因
    //H 的等价置换重复成数百行。within 的绑定列仍完整保留。
    {std::vector<size_t>keep;for(size_t i=0;i<c.ancestors;++i)keep.push_back(i);
      for(const auto&v:c.type_variable)if(v.shared)
        for(size_t i=0;i<v.option.front().size();++i)keep.push_back(v.begin+i);
      std::map<std::vector<i8>,std::vector<i8>>unique_row;
      for(const auto&full:c.allowed){std::vector<i8>projected;projected.reserve(keep.size());
        for(size_t i:keep)projected.push_back(full[i]);
        unique_row.try_emplace(std::move(projected),full);}
      std::vector<Key>projected_key;projected_key.reserve(keep.size());
      for(size_t i:keep)projected_key.push_back(c.key[i]);c.key=std::move(projected_key);
      c.allowed.clear();c.witness.clear();for(auto&[row,full]:unique_row){
        c.allowed.push_back(std::move(row));c.witness.push_back(std::move(full));}}
    if(progress){std::cout<<" allowed="<<c.allowed.size();
      if(x->bound_reference&&!c.type_variable.empty()){
        const auto&v=c.type_variable.front();std::set<std::vector<i8>>environment;
        for(const auto&row:c.allowed)environment.emplace(
          row.begin()+v.begin,row.begin()+v.begin+placement[block][v.term].size());
        std::cout<<" env=";for(const auto&word:environment){std::cout<<'[';
          for(i8 digit:word)std::cout<<(unsigned)digit;std::cout<<']';}}
      if(c.allowed.size()<=20){std::cout<<" branches=";
        for(const auto&row:c.allowed){std::cout<<'[';
          for(size_t i=0;i<c.ancestors;++i)std::cout<<(unsigned)row[i];
          std::cout<<']';}}
      std::cout<<'\n'<<std::flush;}
    answer.allowed+=c.allowed.size();
    answer.minimum=std::min(answer.minimum,c.allowed.size());
    answer.maximum=std::max(answer.maximum,c.allowed.size());
    answer.zero+=c.allowed.empty();
    answer.per_cylinder.push_back(c.allowed.size());
    constraint.push_back(std::move(c));
    std::map<Key,i8>prefix_assigned;std::vector<size_t>prefix_selected;
    bool prefix_ok=!stop_on_zero||answer.zero||solvePrefix(constraint.size(),
      &prefix_assigned,&prefix_selected);
    if(stop_on_zero&&!answer.zero&&!prefix_ok){
      if(progress)std::cout<<"      symbolic-x first-unsat-prefix="
        <<constraint.size()<<" at="<<termPath(part[block],target[target_at])
        <<'\n';
      if(progress){const auto&last=constraint.back();std::set<const Term*>shown;
        for(const auto&last_key:last.key){const Term*u=last_key.first;
          if((u->kind!=construction_frontend::Kind::Split&&
              u->kind!=construction_frontend::Kind::Arrow)||!shown.insert(u).second)continue;
          size_t uses=0;for(const auto&other:constraint)
            uses+=std::any_of(other.key.begin(),other.key.end(),
              [&](const Key&key){return key.first==u;});
          if(uses<2)continue;std::cout<<"        shared "<<(unsigned)u->prime<<"↑:";
          for(size_t ci=0;ci<constraint.size();++ci){const auto&other=constraint[ci];
            for(size_t column=0;column<other.key.size();++column)if(other.key[column].first==u){
              std::set<i8>domain;for(const auto&row:other.allowed)domain.insert(row[column]);
              std::cout<<" x"<<ci+1<<'['<<(unsigned)other.key[column].second<<"]={";
              bool first=true;for(i8 digit:domain){if(!first)std::cout<<',';first=false;
                std::cout<<(unsigned)digit;}std::cout<<'}';break;}}
          std::cout<<'\n';}std::cout<<std::flush;}
      return answer;}
    if(stop_on_zero&&!answer.zero)
      applySolution(prefix_assigned,prefix_selected,constraint.size());
    //构造器这里只把符号匹配当作一次廉价捷径：任一洞没有候选，整组
    //必然无解，应立刻转入反例驱动的多块联动；诊断模式仍会列完全部洞。
    if(stop_on_zero&&answer.zero)return answer;}
  //少数圆柱没有候选时，仍先解其余约束的最大可行部分。这样联动前序块
  //只需处理真正的零候选洞，不会把本来已有位置的 x 也误报成失败。
  if(answer.zero)std::erase_if(constraint,[](const auto&c){return c.allowed.empty();});
  if(constraint.empty())return answer;

  //assigned[(u,old)] 是该子项实际占用的分支；同一 u 的不同
  //子项不能占用同一分支。每次选当前可行行数最少的约束。
  std::map<Key,i8>assigned;std::vector<size_t>selected;
  if(!solvePrefix(constraint.size(),&assigned,&selected)){
    if(progress){size_t low=1,high=constraint.size();while(low<high){size_t middle=(low+high)/2;
        if(solvePrefix(middle))low=middle+1;else high=middle;}
      std::cout<<"      symbolic-x first-unsat-prefix="<<low;
      if(low<=target.size())std::cout<<" at="<<termPath(part[block],target[low-1]);
      std::cout<<'\n'<<std::flush;}
    return answer;}

  applySolution(assigned,selected,constraint.size());answer.aligned=true;
  answer.solved=!answer.zero;
  return answer;
}

size_t improveObligationPointPlacement(
  const std::vector<construction_frontend::Ptr>&part,size_t block,
  const std::vector<regular_lattice::PadicPoint>&point,
  std::vector<construction_frontend::BranchPlacement>&placement,size_t rounds,
  size_t&candidates,const construction_frontend::Term*focus=nullptr);

bool samePattern(const construction_frontend::Ptr&a,
  const construction_frontend::Ptr&b){
  if(a->kind!=b->kind||a->value!=b->value||a->prime!=b->prime||
      a->power!=b->power||a->fixed_placement!=b->fixed_placement||
       a->bound_reference!=b->bound_reference||a->exact_copy!=b->exact_copy||
      a->reference!=b->reference||a->child.size()!=b->child.size())return false;
  for(size_t i=0;i<a->child.size();++i)if(!samePattern(a->child[i],b->child[i]))return false;
  return true;
}

size_t transplantPattern(const construction_frontend::Ptr&source,
  const construction_frontend::Ptr&target,
  const construction_frontend::BranchPlacement&from,
  construction_frontend::BranchPlacement&to){
  using construction_frontend::Kind;size_t copied=0;
  if(source->kind==Kind::Atom||source->kind==Kind::Split||source->kind==Kind::Arrow){
    auto at=from.find(source.get());to[target.get()]=at==from.end()?
      construction_frontend::defaultPlacement(source.get()):at->second;++copied;}
  for(size_t i=0;i<source->child.size();++i)
    copied+=transplantPattern(source->child[i],target->child[i],from,to);
  return copied;
}

//drop/shift 保留内部节点的 prototype，因此整棵旧模式作为新输入出现时，
//可以沿原路径复制已经证明的代表元。这里只给搜索一个初值；后续反例仍可
//独立调整新出现位置，所以不会把两个本应独立的同形子树错误绑成一个变量。
size_t transplantDerivedPattern(const construction_frontend::Ptr&source,
  const construction_frontend::Ptr&target,
  const construction_frontend::BranchPlacement&from,
  construction_frontend::BranchPlacement&to){
  using construction_frontend::Kind;
  if(target->kind==Kind::Covered&&!target->child.empty()&&
      target->prototype!=source->prototype)
    return transplantDerivedPattern(source,target->child.front(),from,to);
  if(source->prototype!=target->prototype)return 0;
  size_t copied=0;
  if(target->kind==Kind::Atom||target->kind==Kind::Split||target->kind==Kind::Arrow){
    auto at=from.find(source.get());to[target.get()]=at==from.end()?
      construction_frontend::defaultPlacement(source.get()):at->second;++copied;}
  size_t count=std::min(source->child.size(),target->child.size());
  for(size_t i=0;i<count;++i)copied+=transplantDerivedPattern(
    source->child[i],target->child[i],from,to);
  return copied;
}

size_t seedDerivedCopies(const std::vector<construction_frontend::Ptr>&part,
  size_t block,std::vector<construction_frontend::BranchPlacement>&placement){
  //旧实现只拿“整个旧顶层块”去匹配新块的子树，因而像
  //I48_13 这种在 S45/S46 内部已经用过的常用模式根本不会命中。
  //这里按 prototype 给所有前序子结构建表，并用出现最多的已验收
  //代表元给新出现作初值。它仍只是种子，后续搜索可以独立改动。
  struct Vote{std::map<std::vector<i8>,size_t>count;};
  std::unordered_map<const construction_frontend::Term*,Vote>vote;
  for(size_t owner=0;owner<block;++owner)
    for(const auto*u:construction_frontend::placementVariables(part[owner])){
      auto at=placement[owner].find(u);const auto&value=at==placement[owner].end()?
        construction_frontend::defaultPlacement(u):at->second;
      ++vote[u->prototype].count[value];}
  size_t copied=0;for(const auto*u:construction_frontend::placementVariables(part[block])){
    if(placement[block].contains(u))continue;auto found=vote.find(u->prototype);
    if(found==vote.end()||found->second.count.empty())continue;
    const std::vector<i8>*best=nullptr;size_t best_count=0;
    for(const auto&[value,count]:found->second.count)
      if(count>best_count)best=&value,best_count=count;
    placement[block][u]=*best;++copied;}
  return copied;
}

struct RepeatedPrefixSeed{size_t source=SIZE_MAX,inputs=0,variables=0;};

RepeatedPrefixSeed seedRepeatedInputPrefix(
  const std::vector<construction_frontend::Ptr>&part,size_t block,
  std::vector<construction_frontend::BranchPlacement>&placement){
  using construction_frontend::Kind;RepeatedPrefixSeed best;
  const auto&target=part[block];if(target->kind!=Kind::Arrow&&target->kind!=Kind::Split)return best;
  for(size_t source=0;source<block;++source){const auto&old=part[source];
    if((old->kind!=Kind::Arrow&&old->kind!=Kind::Split)||old->child.empty()||
        old->child.size()>target->child.size())continue;
    size_t count=0;while(count<old->child.size()&&
      samePattern(old->child[count],target->child[count]))++count;
    if(count>best.inputs)best.source=source,best.inputs=count;}
  if(best.source==SIZE_MAX)return best;
  //新素数的顶层分支只是在给若干已经满的输入贴标签，整体置换是纯对称。
  //固定它可使后面的派生输入彼此独立，避免搜索把第 11 格与第 12 格互换。
  if(target->prime!=part[best.source]->prime)target->fixed_placement=true;
  for(size_t i=0;i<best.inputs;++i)best.variables+=transplantPattern(
    part[best.source]->child[i],target->child[i],placement[best.source],placement[block]);
  best.variables+=seedDerivedCopies(part,block,placement);
  applyPlacementLinks(splitArrowLinks(target),placement[block]);return best;
}

struct JointPrefixCspAudit{
  bool solved=0,limit_reached=0;size_t iterations=0,clauses=0,alternatives=0,nodes=0;
  size_t failed=SIZE_MAX;regular_lattice::PadicPoint witness;
};

//一次编译前序并集，再分别审核全部裸 x。失败圆柱用不同分支次序抽取
//若干精确余因子见证；已经包含的 60 个圆柱只需审核一次，不重复付费。
std::vector<regular_lattice::PadicPoint> nakedFailureWitnesses(
  const std::vector<construction_frontend::Ptr>&part,size_t block,
  const std::vector<const construction_frontend::Term*>&target,
  const std::vector<construction_frontend::BranchPlacement>&placement,
  size_t state_limit,size_t salts=17,bool progress=true){
  auto auditOne=[&](size_t at,size_t salt)->
      std::optional<regular_lattice::PadicPoint>{
    //ContainmentSolver 的余因子缓存会向 Manager 加节点，不能让多个线程
    //共享一个管理器。每项局部编译换来真正的多核并行，并使峰值 DAG
    //受单个圆柱限制；八路批次在 32 核机器上兼顾吞吐与内存。
    regular_lattice::Manager manager;regular_lattice::Id prior=manager.zero();
    for(size_t i=0;i<block;++i){construction_frontend::LatticeMemo memo;
      prior=manager.unite({prior,construction_frontend::latticeMemo(part[i],manager,
        construction_frontend::LatticeView::Contribution,memo,&placement[i])});}
    auto promised=coveredOccurrenceLattice(
      part[block],target[at],manager,placement[block]);
    construction_frontend::LatticeMemo current_memo;auto available=manager.unite({
      prior,construction_frontend::latticeMemo(part[block],manager,
        construction_frontend::LatticeView::Contribution,current_memo,&placement[block])});
    regular_lattice::ContainmentSolver solver(manager,state_limit,salt);auto result=
      solver.audit({promised},{available});if(result.contained)return std::nullopt;
    return std::move(result.witness);};

  constexpr size_t batch_width=8;
  std::vector<std::optional<regular_lattice::PadicPoint>>initial(target.size());
  for(size_t begin=0;begin<target.size();begin+=batch_width){size_t count=
      std::min(batch_width,target.size()-begin);
    parallelTeam().run(count,[&](size_t job){initial[begin+job]=auditOne(begin+job,0);});
    if(progress)std::cout<<"      naked-batch scan="<<begin+count<<'/'<<target.size()
      <<'\r'<<std::flush;}
  std::vector<size_t>failed;for(size_t i=0;i<target.size();++i)
    if(initial[i])failed.push_back(i);
  if(progress)std::cout<<"      naked-batch failures="<<failed.size()
    <<" salts="<<salts<<"            \n"<<std::flush;

  std::vector<std::pair<size_t,size_t>>job;for(size_t at:failed)
    for(size_t salt=1;salt<salts;++salt)job.push_back({at,salt});
  std::vector<std::optional<regular_lattice::PadicPoint>>extra(job.size());
  for(size_t begin=0;begin<job.size();begin+=batch_width){size_t count=
      std::min(batch_width,job.size()-begin);
    parallelTeam().run(count,[&](size_t slot){auto[at,salt]=job[begin+slot];
      extra[begin+slot]=auditOne(at,salt);});
    if(progress)std::cout<<"      naked-batch cofactors="<<begin+count<<'/'<<job.size()
      <<'\r'<<std::flush;}
  if(progress&&!job.empty())std::cout<<std::string(64,' ')<<'\r'<<std::flush;
  std::vector<regular_lattice::PadicPoint>answer;std::set<std::string>seen;
  auto append=[&](auto&item){if(item&&seen.insert(showPoint(*item)).second)
      answer.push_back(std::move(*item));};
  for(auto&item:initial)append(item);for(auto&item:extra)append(item);
  if(progress)std::cout<<"      naked-batch witnesses="<<answer.size()<<'\n'<<std::flush;
  return answer;
}

/*
裸 x 在当前排列下没有可用位置，并不表示论文的宏观复制无解：Owens
明确允许为“重排后的输入”同步改动旧块。这里把精确裁判给出的空柱面
编译成“某一条真实 Contribution 路径必须覆盖它”的 DNF，再让置换 CSP
联合回溯全部前序块。每个候选都重新检查 O31..当前块，所以 DNF 只是
建议器；最终可信结论仍是分配格上的 exact contained=yes。

当前块的真实 Contribution 也可以参与，但 Covered 始终编译为 0，因此
不会把裸 x 自己循环当成证明。移动 x 后，旧位置的路径约束只是更强的
冗余覆盖要求；是否已经覆盖新位置仍由下一轮精确裁判重新计算。
*/
JointPrefixCspAudit solveNakedWithPrefixCsp(
  const std::vector<construction_frontend::Ptr>&part,size_t block,
  const std::vector<const construction_frontend::Term*>&naked,
  std::vector<construction_frontend::BranchPlacement>&placement,
  size_t state_limit,size_t csp_node_limit,bool progress=true,
  size_t iteration_limit=512,size_t alternative_limit=8192){
  JointPrefixCspAudit answer;if(!block)return answer;
  std::vector<construction_frontend::Ptr>active(part.begin(),part.begin()+block+1);
  //论文的“重排输入”是依赖的传递闭包。O38 的 7↑ 黑格沿用
  //O34，而移动 O34 又必须同步保住 O33 的证明类型；任意固定宽度
  //都可能在闭包中间截断。因此联合模式允许整个已验证前缀重排；
  //solvePlacementClauses 仍只实例化反例路径上出现的变量，没有展开整棵树。
  size_t fixed_prefix=0;
  std::vector<CspClause>clause;std::map<std::string,size_t>repeated;
  std::set<std::string>clause_witness;
  for(size_t iteration=0;iteration<iteration_limit;++iteration){
    answer.iterations=iteration+1;ExactObligationPlacementAudit exact;
    size_t failed=block+1;const char*phase="full";
    //先守住所有已经验收的旧义务。CSP 可以移动旧块，但不能以破坏旧洞
    //为代价填新洞；出现破坏时，最早失败块的反例优先加入约束。
    for(size_t i=0;i<block;++i){exact=auditChronologicalObligationPlacement(
        part,i,placement,state_limit);if(!exact.contained){failed=i;phase="old";break;}}
    if(failed>block){exact=auditTypedObligationPlacement(
        part,block,placement,state_limit);if(!exact.contained)failed=block,phase="typed";}
    if(failed>block){exact=auditChronologicalObligationPlacement(
        part,block,placement,state_limit);if(!exact.contained)failed=block,phase="naked";}
    if(failed>block){answer.solved=true;answer.failed=SIZE_MAX;
      if(progress)std::cout<<"      joint-prefix exact=yes iterations="
        <<answer.iterations<<" clauses="<<clause.size()<<'\n'<<std::flush;break;}

    answer.failed=failed;answer.witness=exact.witness;
    size_t available_count=failed<block?failed+1:block+1;
    std::vector<construction_frontend::Ptr>available(
      part.begin(),part.begin()+available_count);
    std::vector<regular_lattice::PadicPoint>batch{exact.witness};
    if(std::string_view(phase)=="naked"){auto more=nakedFailureWitnesses(
        part,block,naked,placement,state_limit,1);
      batch.insert(batch.end(),std::make_move_iterator(more.begin()),
        std::make_move_iterator(more.end()));}
    std::vector<CspClause>next;for(const auto&base:batch){auto key=showPoint(base);
      if(!clause_witness.insert(key).second)continue;
      auto whole=pointPlacementClause(available,base,alternative_limit,true);
      if(!whole.alternative.empty()){next.push_back(std::move(whole));continue;}
      //没有一条有限前缀路径能吞掉整个柱面时，用不同尾数码渐进细化；
      //是否已经足够仍由下一轮 exact 判断，有限采样本身不构成证明。
      size_t repeat=repeated[key]++;
      constexpr size_t tails=16;for(size_t i=0;i<tails;++i){auto point=base;
        point.random_tail=true;point.seed=0x9e3779b97f4a7c15ULL*
          (1+repeat*tails+i);auto one=pointPlacementClause(
            available,point,alternative_limit,false);
        if(one.alternative.empty()){if(progress)std::cout
            <<"      joint-prefix phase="<<phase<<" failed="<<failed+1
            <<" witness="<<showPoint(exact.witness,8)<<" paths=0\n"<<std::flush;
          return answer;}next.push_back(std::move(one));}}
    if(next.empty()){if(progress)std::cout<<"      joint-prefix repeated-witness="
        <<showPoint(exact.witness,8)<<'\n'<<std::flush;return answer;}
    //当前裸洞通常只有几十条宏观可行路径。先保留第一条新子句的各个
    //析取支，稍后逐支精算；这相当于人类先问“拿哪一块来补洞”，再让
    //CSP 完成该选择下的细小置换，而不是接受字典序上的第一条路径。
    auto guide=next.front().alternative;size_t new_paths=0;
    for(auto&c:next)new_paths+=c.alternative.size(),clause.push_back(std::move(c));
    //极端情况下滚动旧启发式子句，避免搜索树随诊断历史无限增长；被丢弃
    //的义务若再次破坏，精确裁判会重新给出反例，最终 exact 结论不受影响。
    constexpr size_t clause_window=512;if(clause.size()>clause_window)
      clause.erase(clause.begin(),clause.begin()+(clause.size()-clause_window));
    std::vector<construction_frontend::BranchPlacement>seed(
      placement.begin(),placement.begin()+block+1);
    PlacementCspAudit fitted;PrefixMassAudit fitted_mass;size_t guided=0;
    if(std::string_view(phase)=="naked"&&guide.size()<=256){bool have=false;
      for(const auto&alternative:guide){CspClause force;force.alternative.push_back(alternative);
        auto trial_clause=clause;trial_clause.push_back(std::move(force));
        auto candidate=solvePlacementClauses(
          active,trial_clause,seed,csp_node_limit,fixed_prefix);
        answer.nodes+=candidate.nodes;answer.limit_reached|=candidate.limit_reached;
        if(!candidate.solved)continue;++guided;auto trial=placement;
        std::copy(candidate.placement.begin(),candidate.placement.end(),trial.begin());
        auto mass=chronologicalPrefixPlacementMass(
          part,block,trial,state_limit);
        constexpr long double epsilon=1e-18L;bool better=!have||
          mass.earlier+epsilon<fitted_mass.earlier||
          (std::abs(mass.earlier-fitted_mass.earlier)<=epsilon&&
            mass.current+epsilon<fitted_mass.current);
        if(better)fitted=std::move(candidate),fitted_mass=mass,have=true;
        if(mass.earlier<=epsilon&&mass.current<=epsilon)break;}
      if(!have)fitted=solvePlacementClauses(
        active,clause,seed,csp_node_limit,fixed_prefix),answer.nodes+=fitted.nodes,
        answer.limit_reached|=fitted.limit_reached;
    }else fitted=solvePlacementClauses(
      active,clause,seed,csp_node_limit,fixed_prefix),answer.nodes+=fitted.nodes,
      answer.limit_reached|=fitted.limit_reached;
    answer.clauses=clause.size();answer.alternatives=fitted.alternatives;
    if(progress)std::cout<<"      joint-prefix iteration="<<iteration+1
      <<" phase="<<phase<<" failed="<<failed+1
      <<" witness="<<showPoint(exact.witness,8)
      <<" new-paths="<<new_paths<<" clauses="<<clause.size()
      <<" guided="<<guided
      <<" fixed="<<fixed_prefix
      <<" mass="<<(double)fitted_mass.earlier<<'/'<<(double)fitted_mass.current
      <<" csp-nodes="<<fitted.nodes
      <<" solved="<<(fitted.solved?"yes":"no")
      <<" limit="<<(fitted.limit_reached?"yes":"no")<<'\n'<<std::flush;
    if(!fitted.solved)return answer;
    std::copy(fitted.placement.begin(),fitted.placement.end(),placement.begin());
  }
  return answer;
}

//只读诊断入口：验证某一顶层块的裸 x 是否能按完整乘积上下文嵌入
//此前覆盖。它不保存 .nrep，适合在录入具名洞前查看候选规模。
int diagnoseNakedBlock(unsigned id,const std::string&label,size_t state_limit=2000000,
  bool save=false,size_t csp_node_limit=2000000){
  construction_frontend::Document document(constructionSource(id));auto root=document.parse();
  auto labels=document.coverLabels();std::vector<construction_frontend::Ptr>part=
    root->kind==construction_frontend::Kind::Sum?root->child:
      std::vector<construction_frontend::Ptr>{root};
  for(auto&u:part)u=construction_frontend::copy(u);
  auto found=std::find(labels.begin(),labels.end(),label);
  if(found==labels.end())throw std::runtime_error("没有这个顶层块: "+label);
  size_t block=(size_t)(found-labels.begin());
  std::vector<construction_frontend::BranchPlacement>placement(part.size());
  size_t resumed=loadRepresentativeCheckpoint(
    id,part,placement,nullptr,nullptr,true);
  //具名子形状会改变当前块内部的遍历编号；旧检查点只有此前块仍可按
  //编号安全复用。当前块及后续块一律从标准分支重新开始。
  for(size_t i=block;i<placement.size();++i)placement[i].clear();
  auto repeated=seedRepeatedInputPrefix(part,block,placement);
  if(repeated.source!=SIZE_MAX)std::cout<<id<<" / "<<label
    <<": reuse="<<labels[repeated.source]<<" inputs="<<repeated.inputs
    <<" variables="<<repeated.variables<<'\n'<<std::flush;
  auto naked=nakedCoveredTerms(part[block]);auto covered=coveredTerms(part[block]);
  //重复结构的代表元种子有时已经是完整解（例如 S46 复制 S45）。
  //先用一次 exact 快速验收，避免对已经合法的数十个复制 x
  //重新枚举所有宏观匹配。
  {auto initial=auditChronologicalObligationPlacement(
      part,block,placement,state_limit);
    if(initial.contained){if(save)saveRepresentativeCheckpoint(id,part,placement);
      std::cout<<id<<" / "<<label<<": initial-context=yes states="<<initial.states
        <<(save?" saved=yes":"")<<'\n';return 0;}}
  //先直接解“每个 x 落在哪个已覆盖圆柱”。这是论文图表中的
  //宏观匹配，比逐个反例推动代表元更接近人工验证的过程。
  if(!covered.empty()){
    auto symbolic=solveNakedFromPrior(
      part,block,covered,placement,state_limit,false,true,save);
    std::cout<<id<<" / "<<label<<": symbolic-covered="<<symbolic.cylinders
      <<" candidates="<<symbolic.candidates<<" allowed="<<symbolic.allowed
      <<" zero="<<symbolic.zero<<" solved="<<(symbolic.solved?"yes":"no")<<'\n';
    if(symbolic.solved){auto exact=auditChronologicalObligationPlacement(
        part,block,placement,state_limit);
      std::cout<<"  symbolic-context="<<(exact.contained?"yes":"no")
        <<" states="<<exact.states;
      if(!exact.contained)std::cout<<" witness="<<showPoint(exact.witness,8);
      std::cout<<'\n';
      if(exact.contained){if(save)saveRepresentativeCheckpoint(id,part,placement);
        std::cout<<"  combined-context=yes"<<(save?" saved=yes":"")<<'\n';return 0;}}}
  std::vector<construction_frontend::Ptr>
    active(part.begin(),part.begin()+block+1);
  std::vector<CspClause>typed_clause;std::vector<regular_lattice::PadicPoint>point_history;
  bool typed_ok=false;
  //具名 x 有时需要与它所引用的旧块同步换位。只移当前块的
  //坐标下降若迟迟不收敛，就不应把同一批冲突打印几百次；
  //保存模式稍后会把最近前缀一起交给联合 CSP，并再做 exact 验收。
  size_t typed_local_limit=save?24:8;
  for(size_t iteration=0;iteration<typed_local_limit;++iteration){size_t failed=block+1;
    ExactObligationPlacementAudit exact;for(size_t i=0;i<=block;++i){
      exact=i==block&&!naked.empty()?
        auditTypedObligationPlacement(part,i,placement,state_limit):
        auditChronologicalObligationPlacement(part,i,placement,state_limit);
      if(!exact.contained){failed=i;break;}}
    std::cout<<id<<" / "<<label<<": joint-exact="<<iteration+1
      <<" contained="<<(failed>block?"yes":"no")<<" states="<<exact.states<<std::flush;
    if(failed>block){std::cout<<'\n';typed_ok=true;break;}
    if(failed<block){std::cout<<" failed="<<labels[failed]
        <<"; 请先保存这个较早块的合法证书\n";return 4;}
    {construction_frontend::TermPointEvaluator explain(
        exact.witness,placement[block],true,false);const auto*x=
        explain.coveredWitness(part[block]);
      if(x){point_history.push_back(exact.witness);auto before=placement[block];
        size_t local_candidates=0,missing=improveObligationPointPlacement(
          part,block,point_history,placement,2,local_candidates,x);
        if(before!=placement[block]){std::cout<<" failed="<<labels[failed]
          <<" witness="<<showPoint(exact.witness,8)
          <<" x="<<(x?(construction_frontend::nakedCovered(x)?"naked":
            (x->reference.empty()?"derived":x->reference)):"?")
          <<" at="<<(x?termPath(part[block],x):"?")
          <<" local-candidates="<<local_candidates<<" sampled-bad="<<missing
          <<'\n'<<std::flush;continue;}
        std::cout<<" local-stuck="<<(construction_frontend::nakedCovered(x)?"naked":
          (x->reference.empty()?"derived":x->reference))
          <<" sampled-bad="<<missing<<"; entering-csp"<<'\n'<<std::flush;}}
    std::vector<construction_frontend::Ptr>available(
      part.begin(),part.begin()+failed+1);
    auto clause=pointPlacementClause(available,exact.witness,8192,true);
    if(clause.alternative.empty())clause=
      pointPlacementClause(available,exact.witness,8192,false);
    if(clause.alternative.empty()){std::cout<<" failed="<<labels[failed]
        <<" witness="<<showPoint(exact.witness,8)
        <<" paths=0\n";break;}
    typed_clause.push_back(std::move(clause));
    //子句只是找候选的启发式缓存，不属于证明对象。长期保留全部历史会把
    //局部换位重新变成指数回溯；较老柱面若被破坏，下一次精确审计会重新
    //给出它，因此滚动窗口不影响最终 exact contained=yes 的可信度。
    constexpr size_t clause_window=256;if(typed_clause.size()>clause_window)
      typed_clause.erase(typed_clause.begin());
    std::vector<
      construction_frontend::BranchPlacement>active_placement(
        placement.begin(),placement.begin()+block+1);
    auto fitted=solvePlacementClauses(
      active,typed_clause,active_placement,csp_node_limit,block);
    std::cout<<" failed="<<labels[failed]
      <<" witness="<<showPoint(exact.witness,8)
      <<" paths="<<typed_clause.back().alternative.size()
      <<" csp-nodes="<<fitted.nodes
      <<" solved="<<(fitted.solved?"yes":"no")<<'\n'<<std::flush;
    if(!fitted.solved)break;std::copy(fitted.placement.begin(),fitted.placement.end(),
      placement.begin());}
  if(!typed_ok){
    if(save){std::cout<<"  当前块局部换位未收敛；开始联合重排最近前缀\n"<<std::flush;
      auto joint=solveNakedWithPrefixCsp(
        part,block,naked,placement,state_limit,csp_node_limit,true);
      std::cout<<id<<" / "<<label<<": joint-prefix solved="
        <<(joint.solved?"yes":"no")<<" iterations="<<joint.iterations
        <<" clauses="<<joint.clauses<<" alternatives="<<joint.alternatives
        <<" csp-nodes="<<joint.nodes
        <<" limit="<<(joint.limit_reached?"yes":"no")<<'\n';
      if(joint.solved){saveRepresentativeCheckpoint(id,part,placement);
        std::cout<<"  combined-context=yes saved=yes\n";return 0;}}
    return 3;
  }
  if(naked.empty()){
    if(save)saveRepresentativeCheckpoint(id,part,placement);
    std::cout<<id<<" / "<<label<<": seed="<<resumed
      <<" prefix-contained=yes"<<(save?" saved=yes":"")<<'\n';return 0;}
  auto audit=solveNakedFromPrior(
    part,block,naked,placement,state_limit,true,true,save);
  std::cout<<id<<" / "<<label<<": seed="<<resumed
    <<" x="<<audit.cylinders<<" candidates="<<audit.candidates
    <<" allowed="<<audit.allowed<<" range="
    <<(audit.minimum==std::numeric_limits<size_t>::max()?0:audit.minimum)
    <<".."<<audit.maximum<<" zero="<<audit.zero
    <<" aligned="<<(audit.aligned?"partial":"no")
    <<" solved="<<(audit.solved?"yes":"no")<<'\n';
  for(size_t i=0;i<audit.per_cylinder.size();++i)std::cout<<"  x "<<i+1<<": allowed="
    <<audit.per_cylinder[i]<<"  "<<termPath(part[block],naked[i])<<'\n';
  if(audit.per_cylinder.size()<naked.size())std::cout<<"  单块候选在首个零圆柱处停止；"
    <<"其余圆柱交给联合精确批处理\n";
  if(audit.solved){auto exact=auditObligationPlacement(part,block,placement,state_limit);
    if(exact.contained){if(save)saveRepresentativeCheckpoint(id,part,placement);
      std::cout<<"  combined-context=yes"<<(save?" saved=yes":"")<<'\n';return 0;}
    std::cout<<"  combined-context=no witness="<<showPoint(exact.witness,8)<<'\n';}
  if(save){std::cout<<"  当前块单独排列不足；开始联合重排前序块\n"<<std::flush;
    auto joint=solveNakedWithPrefixCsp(
      part,block,naked,placement,state_limit,csp_node_limit,true);
    std::cout<<id<<" / "<<label<<": joint-prefix solved="
      <<(joint.solved?"yes":"no")<<" iterations="<<joint.iterations
      <<" clauses="<<joint.clauses<<" alternatives="<<joint.alternatives
      <<" csp-nodes="<<joint.nodes
      <<" limit="<<(joint.limit_reached?"yes":"no")<<'\n';
    if(joint.solved){auto exact=auditChronologicalObligationPlacement(
        part,block,placement,state_limit);
      if(exact.contained){saveRepresentativeCheckpoint(id,part,placement);
        std::cout<<"  combined-context=yes saved=yes\n";return 0;}
      std::cout<<"  combined-context=no witness="<<showPoint(exact.witness,8)<<'\n';}}
  return 3;
}

size_t improveObligationPointPlacement(
  const std::vector<construction_frontend::Ptr>&part,size_t block,
  const std::vector<regular_lattice::PadicPoint>&point,
  std::vector<construction_frontend::BranchPlacement>&placement,size_t rounds,
  size_t&candidates,const construction_frontend::Term*focus){
  using Byte=uint8_t;auto variable=construction_frontend::placementVariables(part[block]);
  auto link=splitArrowLinks(part[block]);
  if(focus){std::set<const construction_frontend::Term*>relevant;
    for(const auto&[u,child]:coveredAncestors(part[block],focus))
      (void)child,relevant.insert(u);
    if(!focus->child.empty())for(const auto*u:
        construction_frontend::placementVariables(focus->child.front()))relevant.insert(u);
    //分裂与它的递归尾共用一份置换；若命中的是尾节点，只保留真正
    //控制它的 master。这样一次反例只扫描祖先链，而不是三份 S45。
    for(const auto&[master,slave]:link)if(relevant.contains(slave))
      relevant.erase(slave),relevant.insert(master);
    std::erase_if(variable,[&](const auto*u){return !relevant.contains(u);});}
  std::set<const construction_frontend::Term*>linked_master;
  for(const auto&[master,arrow]:link)(void)arrow,linked_master.insert(master);
  for(const auto*u:construction_frontend::placementVariables(part[block]))
    if(!placement[block].contains(u))
    placement[block][u]=construction_frontend::defaultPlacement(u);
  applyPlacementLinks(link,placement[block]);
  std::vector<Byte>prior(point.size());
  for(size_t at=0;at<point.size();++at)for(size_t i=0;i<block&&!prior[at];++i)
    prior[at]=construction_frontend::TermPointEvaluator(
      point[at],placement[i]).contains(part[i]);
  auto violation=[&](const construction_frontend::BranchPlacement&trial,size_t at){
    if(prior[at])return false;
    bool promised=construction_frontend::TermPointEvaluator(
      point[at],trial,true,false).contains(part[block]);
    if(!promised)return false;
    return !construction_frontend::TermPointEvaluator(
      point[at],trial).contains(part[block]);};
  std::vector<Byte>bad(point.size());for(size_t at=0;at<point.size();++at)
    bad[at]=violation(placement[block],at);
  auto missing=[&](){return (size_t)std::count(bad.begin(),bad.end(),1);};
  size_t uncovered=missing();
  //这里处理的是精确裁判刚给出的有限反例，而不是重新证明整个格包含。
  //每试一个分支都调用一次状态方程，等于把一次便宜的坐标下降做成了
  //几千次完整证明。只按已经积累的反例计分；接受后再由外层 exact
  //给出证明或新反例，因此不会把抽样成功误当成形式化结论。
  for(size_t round=0;round<rounds&&uncovered;++round){bool changed=false;
    for(const auto*u:variable){auto original=placement[block][u];
      auto option=linked_master.contains(u)&&u->prime<=8&&candidates<6000?
        construction_frontend::branchOptions(u,false).first:
        localPlacementOptions(u,original);
      if(auto at=std::find(option.begin(),option.end(),original);at!=option.end())
        std::iter_swap(option.begin(),at);
      size_t best=0,best_missing=uncovered;
      std::vector<std::vector<Byte>>candidate(option.size(),std::vector<Byte>(point.size()));
      parallelTeam().run(option.size(),[&](size_t choice){
        auto trial=placement[block];trial[u]=option[choice];
        applyPlacementLinks(link,trial);
        for(size_t at=0;at<point.size();++at)
          candidate[choice][at]=violation(trial,at);});
      candidates+=option.size();
      for(size_t choice=0;choice<option.size();++choice){size_t miss=
          (size_t)std::count(candidate[choice].begin(),candidate[choice].end(),1);
        if(miss<best_missing)best_missing=miss,best=choice;}
      if(best!=0){changed=true;placement[block][u]=option[best];
        applyPlacementLinks(link,placement[block]);
        bad=std::move(candidate[best]);uncovered=best_missing;}
    }
    if(!changed)break;
  }
  return missing();
}

size_t improvePrefixObligationPlacement(
  const std::vector<construction_frontend::Ptr>&part,size_t block,
  const std::vector<regular_lattice::PadicPoint>&point,
  std::vector<construction_frontend::BranchPlacement>&placement,size_t rounds,
  size_t&candidates,const std::set<const construction_frontend::Term*>*focus=nullptr){
  using Byte=uint8_t;std::vector<std::vector<PlacementLink>>link(block+1);
  std::set<const construction_frontend::Term*>linked_master,linked_slave,relevant;
  if(focus)relevant=*focus;
  std::vector<std::pair<size_t,const construction_frontend::Term*>>variable;
  for(size_t owner=0;owner<=block;++owner){link[owner]=splitArrowLinks(part[owner]);
    for(const auto&[master,slave]:link[owner]){linked_master.insert(master);
      linked_slave.insert(slave);if(relevant.contains(slave))relevant.insert(master);}
    for(const auto*u:construction_frontend::placementVariables(part[owner])){
      if(!linked_slave.contains(u)&&(!focus||relevant.contains(u)))variable.push_back({owner,u});
      if(!placement[owner].contains(u))
        placement[owner][u]=construction_frontend::defaultPlacement(u);}
    applyPlacementLinks(link[owner],placement[owner]);}
  auto violation=[&](const std::vector<construction_frontend::BranchPlacement>&trial,
      size_t at){bool prior=false;
    for(size_t i=0;i<block&&!prior;++i)prior=
      construction_frontend::TermPointEvaluator(point[at],trial[i]).contains(part[i]);
    if(prior)return false;
    bool promised=construction_frontend::TermPointEvaluator(
      point[at],trial[block],true).contains(part[block]);
    return promised&&!construction_frontend::TermPointEvaluator(
      point[at],trial[block]).contains(part[block]);};
  std::vector<Byte>bad(point.size());for(size_t at=0;at<point.size();++at)
    bad[at]=violation(placement,at);
  auto missing=[&](){return (size_t)std::count(bad.begin(),bad.end(),1);};
  size_t uncovered=missing();auto current=prefixPlacementMass(part,block,placement);
  for(size_t round=0;round<rounds&&current.score>1e-18L;++round){
    struct Move{size_t owner=0,missing=0;const construction_frontend::Term*u=nullptr;
      std::vector<i8>value;std::vector<Byte>bad;};
    std::vector<Move>move;
    for(const auto&[owner,u]:variable){auto original=placement[owner][u];
      auto option=linked_master.contains(u)&&u->prime<=8&&candidates<6000?
        construction_frontend::branchOptions(u,false).first:
        localPlacementOptions(u,original);
      if(auto at=std::find(option.begin(),option.end(),original);at!=option.end())
        std::iter_swap(option.begin(),at);
      std::vector<std::vector<Byte>>candidate(option.size(),std::vector<Byte>(point.size()));
      auto evaluate=[&](size_t choice){auto trial=placement;trial[owner][u]=option[choice];
        applyPlacementLinks(link[owner],trial[owner]);
        for(size_t at=0;at<point.size();++at)candidate[choice][at]=violation(trial,at);};
      parallelTeam().run(option.size(),evaluate);
      candidates+=option.size();
      for(size_t choice=1;choice<option.size();++choice){size_t miss=
          (size_t)std::count(candidate[choice].begin(),candidate[choice].end(),1);
        if(miss<=uncovered)move.push_back(
          {owner,miss,u,option[choice],std::move(candidate[choice])});}
    }
    if(move.empty())break;std::stable_sort(move.begin(),move.end(),[](const auto&a,const auto&b){
      return a.missing<b.missing;});
    //先由所有核并行精算全局最好的少量候选。与“每个变量都做一次 sub”
    //相比，这把精确重放从数千次降到每轮至多 2×硬件线程数。
    size_t exact_count=std::min(move.size(),std::max<size_t>(
      16,2*std::thread::hardware_concurrency()));
    std::vector<PrefixMassAudit>mass(exact_count);
    parallelTeam().run(exact_count,[&](size_t at){auto trial=placement;
      trial[move[at].owner][move[at].u]=move[at].value;
      applyPlacementLinks(link[move[at].owner],trial[move[at].owner]);
      mass[at]=prefixPlacementMass(part,block,trial);});
    size_t best=SIZE_MAX,best_missing=uncovered;PrefixMassAudit best_mass=current;
    for(size_t at=0;at<exact_count;++at)if(
        mass[at].score+1e-18L<best_mass.score||
        (std::abs(mass[at].score-best_mass.score)<=1e-18L&&
          move[at].missing<best_missing))
      best=at,best_mass=mass[at],best_missing=move[at].missing;
    if(best==SIZE_MAX)break;const auto&chosen=move[best];
    placement[chosen.owner][chosen.u]=chosen.value;
    applyPlacementLinks(link[chosen.owner],placement[chosen.owner]);
    current=best_mass;bad=chosen.bad;uncovered=best_missing;
  }
  return missing();
}

int constructContextRepresentatives(unsigned id,size_t witness_limit=512,size_t rounds=3,
  size_t background=512,size_t state_limit=2000000){
  auto begin=Clock::now();construction_frontend::Document document(constructionSource(id));
  auto root=document.parse();auto labels=document.coverLabels();
  std::vector<construction_frontend::Ptr>part=root->kind==construction_frontend::Kind::Sum?
    root->child:std::vector<construction_frontend::Ptr>{root};
  //DAG 仍作为只读模板；代表元属于“出现位置”，搜索副本必须展开。否则
  //两个仅仅长得相同、却位于不同祖先洞中的子式会被错误绑成一个变量。
  for(auto&u:part)u=construction_frontend::copy(u);
  std::vector<construction_frontend::BranchPlacement>placement(part.size());size_t candidates=0;
  std::vector<std::vector<regular_lattice::PadicPoint>>history(part.size());
  size_t resumed=loadRepresentativeCheckpoint(id,part,placement,&history);
  size_t resumed_witnesses=0;for(const auto&x:history)resumed_witnesses+=x.size();
  if(resumed)std::cout<<"恢复代表元检查点: "<<resumed<<" 个变量，"
    <<resumed_witnesses<<" 个反例\n"<<std::flush;
  for(size_t block=0;block<part.size();++block){std::vector<regular_lattice::PadicPoint>point;
    point.reserve(background+witness_limit*16);for(size_t seed=0;seed<background;++seed){
      regular_lattice::PadicPoint p;p.seed=seed+0x9e3779b97f4a7c15ULL*(block+1);
      point.push_back(std::move(p));}
    std::set<std::string>seen,fit_seen;auto&fit_history=history[block];WitnessFitState fit_state;
    for(const auto&p:fit_history)fit_seen.insert(showPoint(p));
    bool solved=false,direct_tried=false,joint_required=false;std::mt19937_64 random(
      0x44c0ffeeULL+block);
    auto naked=nakedCoveredTerms(part[block]);
    for(size_t iteration=0;iteration<=witness_limit;++iteration){auto exact=
        auditObligationPlacement(part,block,placement,state_limit);
      std::cout<<"  "<<block+1<<". "<<(block<labels.size()?labels[block]:"?")
        <<" exact="<<iteration+1<<" contained="<<(exact.contained?"yes":"no")
        <<" states="<<exact.states<<" nodes="<<exact.nodes<<" check="<<exact.seconds<<" s";
      if(exact.contained){std::cout<<'\n'<<std::flush;solved=true;break;}
      std::string key=showPoint(exact.witness);std::cout<<" witness="
        <<showPoint(exact.witness,7);
      if(fit_seen.insert(key).second)fit_history.push_back(exact.witness);
      construction_frontend::TermPointEvaluator explain(
        exact.witness,placement[block],true);auto x=explain.coveredWitness(part[block]);
      if(x)std::cout<<" x="<<(construction_frontend::nakedCovered(x)?"naked":
          (x->reference.empty()?"derived":x->reference))
        <<" at="<<termPath(part[block],x);
      std::cout<<'\n'<<std::flush;
      if(x&&construction_frontend::nakedCovered(x)){
        //先把整组裸 x 看成“应嵌入真实新增类与前序并集”的有限单射问题。
        //Contribution 视图已经令所有 x=0，所以 include_current 不会
        //循环使用承诺本身；它只允许同一顶层块中的真实兄弟项作见证。
        if(!direct_tried){direct_tried=true;auto direct=solveNakedFromPrior(
            part,block,naked,placement,state_limit,true,true,true);
          candidates+=direct.candidates;
          std::cout<<"      symbolic-x cylinders="<<direct.cylinders
            <<" candidates="<<direct.candidates<<" allowed="<<direct.allowed
            <<" range="<<(direct.minimum==std::numeric_limits<size_t>::max()?0:
              direct.minimum)<<".."<<direct.maximum<<" zero="<<direct.zero
            <<" solved="<<(direct.solved?"yes":"no")<<'\n'<<std::flush;
          if(direct.solved){saveRepresentativeCheckpoint(
              id,part,placement,&history);continue;}
          joint_required=direct.zero!=0;}
        if(!joint_required){
          auto fitted=improveWitnessFit(
            part,block,exact.witness,fit_history,placement,fit_state);
          candidates+=fitted.candidates;
          std::cout<<"      witness-fit candidates="<<fitted.candidates
            <<" score="<<(double)fitted.score
            <<" improved="<<(fitted.changed?"yes":"no")<<'\n'<<std::flush;
          if(fitted.changed){saveRepresentativeCheckpoint(id,part,placement,&history);continue;}
          auto aligned=alignNakedCoveredCylinder(part,block,x,placement);
          candidates+=aligned.candidates;
          std::cout<<"      cylinder candidates="<<aligned.candidates
            <<" mass="<<std::setprecision(10)<<(double)aligned.mass
            <<" score="<<(double)aligned.score<<" full="<<(aligned.full?"yes":"no")
            <<" changed="<<(aligned.changed?"yes":"no")<<'\n'<<std::flush;
          if(aligned.changed){saveRepresentativeCheckpoint(id,part,placement,&history);continue;}
          auto focused=improveNakedCylinder(part,block,naked,placement,1);
          candidates+=focused.candidates;
          std::cout<<"      focused x="<<naked.size()<<" mass="<<(double)focused.mass
            <<" score="<<(double)focused.score
            <<" candidates="<<focused.candidates<<'\n'<<std::flush;
          if(focused.changed){saveRepresentativeCheckpoint(id,part,placement,&history);continue;}

          //裸 x 的目标是整个区块中所有裸 x 的圆柱质量之和，再加上
          //前缀义务的精确质量。下面的多尺度扰动也只能按这一个目标
          //接受；不能再落入后面的普通反例回退，否则会破坏已经对齐的
          //其他圆柱，并在两个裸 x 之间循环。
          auto escaped=escapeNakedCylinder(part,block,naked,placement,
            0xc001d00dULL+block*257+iteration,8,256);
          candidates+=escaped.candidates;
          std::cout<<"      basin candidates="<<escaped.candidates
            <<" mass="<<(double)escaped.mass<<" score="<<(double)escaped.score
            <<" improved="<<(escaped.changed?"yes":"no")<<'\n'<<std::flush;
          if(escaped.changed){
            saveRepresentativeCheckpoint(id,part,placement,&history);continue;}
          std::cout<<"      精确势能停滞；转入当前反例导向，仍只接受 sub 测度不增\n"
            <<std::flush;
        }else{std::cout<<"      单块无解；转入前序与当前块的联合 sub 搜索\n"<<std::flush;
          auto joint=improveJointWitnessFit(part,block,exact.witness,placement);
          candidates+=joint.candidates;
          std::cout<<"      path-fit candidates="<<joint.candidates
            <<" exact="<<joint.exact<<" mass="<<(double)joint.before.current
            <<"->"<<(double)joint.after.current
            <<" earlier="<<(double)joint.after.earlier
            <<" improved="<<(joint.changed?"yes":"no")<<'\n'<<std::flush;
          if(joint.changed){saveRepresentativeCheckpoint(
              id,part,placement,&history);continue;}}
      }
      if(iteration==witness_limit)break;
      seen.insert(key);
      //同一正则差集用不同分支次序提取一批反例；保留精确前缀，再改变
      //未约束尾数码，避免局部改进只记住字典序最小的一个角点。
      std::vector<regular_lattice::PadicPoint>batch{exact.witness};
      for(uint64_t salt=1;salt<32;++salt){auto more=
          auditObligationPlacement(part,block,placement,state_limit,salt);
        if(more.contained)continue;
        std::string more_key=showPoint(more.witness);
        if(seen.insert(more_key).second)batch.push_back(std::move(more.witness));}
      for(auto witness:batch)for(size_t copy=0;copy<4;++copy){
        witness.random_tail=true;witness.seed=0x9e3779b97f4a7c15ULL*(point.size()+1);
        point.push_back(witness);}
      auto focus_begin=Clock::now();std::set<const construction_frontend::Term*>focus,
        fallback_focus;
      std::vector<construction_frontend::Ptr>active(
        part.begin(),part.begin()+block+1);
      for(const auto&witness:batch){auto clause=
          pointPlacementClause(active,witness,joint_required?256:1024,false);
        for(const auto&alternative:clause.alternative)
          for(const auto&literal:alternative){fallback_focus.insert(literal.term);
            //联合模式只改此前真实贡献；当前块移动裸洞只能把同一个缺口
            //从一格搬到另一格。保留若干完整命中路径，则会同时带上 11
            //祖先及其下方 2/3/5/... 的必要局部变量。
            if(!joint_required||literal.block<block)
              focus.insert(literal.term);}}
      if(focus.empty())focus=std::move(fallback_focus);
      std::cout<<"      focus paths="<<focus.size()<<" build="
        <<seconds(focus_begin)<<" s\n"<<std::flush;
      //单块圆柱已经证明无解时，统一平移前序与当前坐标不会改变相对
      //缺口；直接搜索反例能命中的局部路径，避免十余次无效全前缀审计。
      if(!joint_required)improvePrefixGroupShifts(part,block,placement,candidates);
      auto local_begin=Clock::now();
      size_t missing=improvePrefixObligationPlacement(
        part,block,point,placement,rounds,candidates,&focus);
      std::cout<<"      focused-sub="<<seconds(local_begin)<<" s\n"<<std::flush;
      auto best_mass=prefixPlacementMass(part,block,placement);
      auto best=placement;size_t best_missing=missing;
      std::vector<std::pair<size_t,const construction_frontend::Term*>>variable;
      for(size_t owner=0;owner<=block;++owner)
        for(const auto*u:construction_frontend::placementVariables(part[owner]))
          if(focus.contains(u))variable.push_back({owner,u});
      //单变量下降会停在“必须同时换两条以上路径”的盆地边缘。联合模式下
      //并行抽取多尺度换位：每个候选先完整重放 O31..当前块，只保留此前
      //义务仍为 0 且当前精确 sub 测度下降者。随机性只跨越搜索盆地，接受
      //条件仍是精确分配格计算，因此不会进入证书的信任边界。
      if(joint_required&&!variable.empty()){
        auto jump_begin=Clock::now();size_t jump_count=std::max<size_t>(
          32,2*std::thread::hardware_concurrency());
        std::vector<decltype(placement)>jump(jump_count);
        std::vector<PrefixMassAudit>jump_mass(jump_count);
        parallelTeam().run(jump_count,[&](size_t job){auto trial=placement;
          std::mt19937_64 engine(0x6a09e667f3bcc909ULL^
            ((uint64_t)block<<48)^((uint64_t)iteration<<24)^job);
          size_t mutations=std::min(variable.size(),size_t{2}<<(job%6));
          std::set<size_t>touched;
          for(size_t k=0;k<mutations;++k){auto [owner,u]=
              variable[engine()%variable.size()];auto current=trial[owner][u];
            auto option=localPlacementOptions(u,current);if(option.size()<2)continue;
            trial[owner][u]=option[1+engine()%(option.size()-1)];touched.insert(owner);}
          for(size_t owner:touched)applyPlacementLinks(
            splitArrowLinks(part[owner]),trial[owner]);
          jump_mass[job]=prefixPlacementMass(part,block,trial);
          jump[job]=std::move(trial);});
        candidates+=jump_count;size_t jump_best=SIZE_MAX;
        for(size_t at=0;at<jump_count;++at)if(jump_mass[at].earlier<=1e-18L&&
            jump_mass[at].current+1e-18L<best_mass.current)
          jump_best=at,best_mass=jump_mass[at];
        if(jump_best!=SIZE_MAX){auto trial=std::move(jump[jump_best]);
          size_t trial_missing=improvePrefixObligationPlacement(
            part,block,point,trial,rounds,candidates,&focus);
          auto trial_mass=prefixPlacementMass(part,block,trial);
          if(trial_mass.earlier<=1e-18L&&trial_mass.current+1e-18L<
              prefixPlacementMass(part,block,placement).current)
            placement=std::move(trial),best=placement,best_mass=trial_mass,
              best_missing=trial_missing;
        }
        std::cout<<"      joint-jump="<<jump_count<<" mass="
          <<(double)best_mass.current<<" earlier="<<(double)best_mass.earlier
          <<" time="<<seconds(jump_begin)<<" s\n"<<std::flush;
      }
      size_t restart_limit=joint_required?2:8;
      for(size_t restart=0;restart<restart_limit&&!variable.empty();++restart){auto trial=placement;
        size_t mutations=std::min(variable.size(),size_t{2}<<std::min<size_t>(restart,7));
        for(size_t k=0;k<mutations;++k){auto [owner,u]=
            variable[random()%variable.size()];auto current=trial[owner][u];
          auto option=localPlacementOptions(u,current);
          trial[owner][u]=option[random()%option.size()];}
        if(!joint_required)improvePrefixGroupShifts(part,block,trial,candidates,2);
        size_t trial_missing=improvePrefixObligationPlacement(
          part,block,point,trial,rounds,candidates,&focus);
        auto trial_mass=prefixPlacementMass(part,block,trial);
        if(trial_mass.score+1e-18L<best_mass.score||
            (std::abs(trial_mass.score-best_mass.score)<=1e-18L&&trial_missing<best_missing)){
          best_mass=trial_mass;best_missing=trial_missing;best=std::move(trial);}}
      placement=std::move(best);missing=best_missing;
      saveRepresentativeCheckpoint(id,part,placement,&history);
      std::cout<<"      local witnesses="<<seen.size()<<" bad="<<missing
        <<" mass="<<std::setprecision(10)<<(double)best_mass.current
        <<" earlier="<<(double)best_mass.earlier
        <<" focus="<<focus.size()<<" candidates="<<candidates<<'\n'<<std::flush;
    }
    if(!solved){std::cout<<"结论: CONTEXT_REPRESENTATIVE_SEARCH_INCOMPLETE\n";return 3;}
  }
  auto exact=auditPlacement(part,placement,state_limit);
  std::cout<<"全部上下文义务已解除；global-full="<<(exact.full?"yes":"no")
    <<" states="<<exact.states<<" nodes="<<exact.nodes
    <<" total="<<seconds(begin)<<" s\n";
  if(!exact.full)std::cout<<"全局未覆盖见证: "<<showPoint(exact.witness,10)<<'\n';
  std::cout<<"结论: "<<(exact.full?"EXACT_REPRESENTATIVES_FOUND":
    "CONTEXTS_VERIFIED_BUT_GLOBAL_COVER_PENDING")<<'\n';
  return exact.full?0:3;
}

int constructRepresentatives(unsigned id,size_t witness_limit=512,size_t rounds=3,
  size_t background=2048,size_t state_limit=2000000){
  (void)rounds;auto begin=Clock::now();
  construction_frontend::Document document(constructionSource(id));auto root=document.parse();
  std::vector<construction_frontend::Ptr>part=root->kind==construction_frontend::Kind::Sum?
    root->child:std::vector<construction_frontend::Ptr>{root};
  for(auto&u:part)u=construction_frontend::copy(u);
  std::vector<construction_frontend::BranchPlacement>placement(part.size());
  std::vector<std::vector<regular_lattice::PadicPoint>>history(part.size()+1);
  std::vector<regular_lattice::PadicPoint>cylinder_history;
  size_t resumed=loadRepresentativeCheckpoint(
    id,part,placement,&history,&cylinder_history);
  auto&global_history=history.back();std::set<std::string>seen;
  for(const auto&p:global_history)seen.insert(showPoint(p));
  std::cout<<"恢复代表元检查点: "<<resumed<<" 个变量，"
    <<global_history.size()<<" 个全局反例，"<<cylinder_history.size()
    <<" 个已消去柱面\n"<<std::flush;
  WitnessFitState state;IncrementalPlacementAudit exact_cache(part.size());size_t candidates=0;
  bool dirty=false;size_t saved_cylinders=cylinder_history.size();
  for(size_t iteration=0;iteration<=witness_limit;++iteration){auto exact=
      auditPlacement(part,placement,exact_cache,state_limit);
    std::cout<<"  exact="<<iteration+1<<" full="<<(exact.full?"yes":"no")
      <<" states="<<exact.states<<" nodes="<<exact.nodes<<" check="<<exact.seconds<<" s";
    if(exact.full){if(dirty)saveRepresentativeCheckpoint(
        id,part,placement,&history,&cylinder_history);
      std::cout<<"\nplacements="<<candidates<<" witnesses="
        <<global_history.size()<<" total="<<seconds(begin)
        <<" s\n结论: EXACT_REPRESENTATIVES_FOUND\n";return 0;}
    std::string key=showPoint(exact.witness);std::cout<<" witness="
      <<showPoint(exact.witness,8)<<" point-hits=";
    size_t hits=0;for(size_t block=0;block<part.size();++block)if(
        construction_frontend::TermPointEvaluator(exact.witness,placement[block]).
          contains(part[block]))std::cout<<(hits++?",":"")<<block+1;
    if(!hits)std::cout<<0;
    std::cout<<'\n'<<std::flush;
    if(iteration==witness_limit)break;
    if(seen.insert(key).second)global_history.push_back(exact.witness);
    auto cylinder=improveGlobalCylinderFit(part,exact.witness,cylinder_history,
      global_history,placement,exact_cache,256,global_history.size(),state_limit);
    candidates+=cylinder.candidates;
    std::cout<<"      cylinder-fit candidates="<<cylinder.candidates
      <<" states="<<cylinder.states
      <<" owner="<<(cylinder.owner==SIZE_MAX?0:cylinder.owner+1)
      <<" time="<<cylinder.seconds
      <<" [gen="<<cylinder.generation_seconds
      <<" hist="<<cylinder.history_seconds
      <<" compile="<<cylinder.compilation_seconds
      <<" solve="<<cylinder.solver_seconds<<"] rejected="
      <<cylinder.point_rejected<<'/'<<cylinder.history_rejected<<'/'
      <<cylinder.exact_rejected
      <<" improved="<<(cylinder.changed?"yes":"no")<<'\n'<<std::flush;
    if(cylinder.changed){cylinder_history.push_back(exact.witness);state={};dirty=true;
      if(cylinder_history.size()-saved_cylinders>=16){saveRepresentativeCheckpoint(
          id,part,placement,&history,&cylinder_history);dirty=false;
        saved_cylinders=cylinder_history.size();}
      continue;}
    if(!cylinder_history.empty()){
      std::cout<<"      单块不能在保留全部已消去柱面的同时继续；需要多块联动\n"
        <<std::flush;break;}
    std::vector<regular_lattice::PadicPoint>guide;guide.reserve(background);
    for(size_t sample=0;sample<background;++sample){auto tail=exact.witness;
      tail.random_tail=true;tail.seed=0x9e3779b97f4a7c15ULL*
        (global_history.size()*257+sample+1);guide.push_back(std::move(tail));}
    auto fitted=improveGlobalWitnessFit(
      part,exact.witness,global_history,guide,placement,state,256,
      global_history.size());candidates+=fitted.candidates;
    std::cout<<"      witness-fit candidates="<<fitted.candidates
      <<" score="<<(double)fitted.score
      <<" guide="<<fitted.guide<<'/'<<guide.size()
      <<" owner="<<(fitted.owner==SIZE_MAX?0:fitted.owner+1)
      <<" improved="<<(fitted.changed?"yes":"no")<<'\n'<<std::flush;
    if(!fitted.changed)break;
    dirty=true;
  }
  if(dirty)saveRepresentativeCheckpoint(id,part,placement,&history,&cylinder_history);
  std::cout<<"结论: REPRESENTATIVE_SEARCH_INCOMPLETE\n";return 3;
}

//反例路径 DNF + 置换 CSP。与逐柱面冻结不同，它可以同时回溯全部旧块；
//只有精确裁判给出 full 后才写正式 .nrep，未完成试跑不污染检查点。
int solveRepresentatives(unsigned id,size_t witness_limit=1024,
  size_t alternative_limit=8192,size_t csp_node_limit=2000000,
  size_t state_limit=2000000,bool paper_seed=false){
  auto begin=Clock::now();construction_frontend::Document document(constructionSource(id));
  auto root=document.parse();std::vector<construction_frontend::Ptr>part=
    root->kind==construction_frontend::Kind::Sum?root->child:
      std::vector<construction_frontend::Ptr>{root};
  for(auto&u:part)u=construction_frontend::copy(u);
  std::vector<construction_frontend::BranchPlacement>placement(part.size());
  size_t resumed=0;
  if(paper_seed){if(id!=40)throw std::runtime_error("论文位置表只支持 40");
    placement=paper40_branches::assign(part,document.coverLabels());}
  else resumed=loadRepresentativeCheckpoint(id,part,placement);
  for(size_t block=0;block<part.size();++block)
    for(const auto*u:construction_frontend::placementVariables(part[block])){
      if(!placement[block].contains(u))placement[block][u]=
        construction_frontend::defaultPlacement(u);
      //p↑ 的原定义沿 p-1 递归；只搜索有限出口及固定前缀的位置。
      if(u->kind==construction_frontend::Kind::Arrow){auto&v=placement[block][u];
        auto at=std::find(v.begin(),v.begin()+u->prime,u->prime-1);
        std::iter_swap(at,v.begin()+u->prime-1);}
    }
  std::vector<CspClause>clause;std::vector<regular_lattice::PadicPoint>witness;
  std::set<std::string>seen;
  std::cout<<id<<" 构造：全局反例路径 CSP；seed="<<resumed
    <<" 个代表元变量；箭头固定按 p-1 递归\n"<<std::flush;
  for(size_t iteration=0;iteration<=witness_limit;++iteration){auto exact=
      auditPlacement(part,placement,state_limit);
    std::cout<<"  exact="<<iteration+1<<" full="<<(exact.full?"yes":"no")
      <<" states="<<exact.states<<" nodes="<<exact.nodes
      <<" check="<<exact.seconds<<" s";
    if(exact.full){exportExplicitBranches(id,document,part,placement,state_limit,paper_seed?".search":"");
      saveRepresentativeCheckpoint(id,part,placement);
      std::cout<<"\nclauses="<<clause.size()<<" total="<<seconds(begin)
        <<" s\n结论: EXACT_REPRESENTATIVES_FOUND\n";return 0;}
    std::cout<<" witness="<<showPoint(exact.witness,8)<<'\n'<<std::flush;
    if(iteration==witness_limit)break;
    std::string key=showPoint(exact.witness);if(!seen.insert(key).second){
      std::cout<<"同一精确反例再次出现；路径约束与点解释器不一致\n"
        <<"结论: REPRESENTATIVE_CSP_INCONSISTENT\n";return 2;}
    //精确裁判按内部坐标次序返回一个空柱面，其中常混有已经无关的
    //高素数位。先用同一个并集逐位尝试删除；后续 CSP 因而看到的是
    //更接近人类证明里“还剩一个 q↑”的宏观空洞，而不是任意尾点。
    auto cylinder=generalizeUncoveredCylinder(part,placement,exact.witness);
    std::cout<<"      generalized="<<showPoint(cylinder,8)<<'\n'<<std::flush;
    //先要求一条 AST 路径的全部前缀都已包含在反例 prefix 中；这会
    //一次消去整个柱面。只有不存在这种粗路径时，才并行约束多个尾点。
    auto whole=pointPlacementClause(part,cylinder,alternative_limit,true,true);
    if(!whole.alternative.empty()){
      std::cout<<"      whole-cylinder paths="<<whole.alternative.size()
        <<" truncated="<<(whole.truncated?"yes":"no")<<std::flush;
      clause.push_back(std::move(whole));witness.push_back(cylinder);
    }else{
      constexpr size_t tails=16;std::vector<regular_lattice::PadicPoint>batch(tails);
      batch[0]=cylinder;for(size_t i=1;i<tails;++i){batch[i]=cylinder;
        batch[i].random_tail=true;batch[i].seed=0x9e3779b97f4a7c15ULL*
          (iteration*tails+i+1);}
      std::vector<CspClause>next(tails);parallelTeam().run(tails,[&](size_t i){
        next[i]=pointPlacementClause(part,batch[i],alternative_limit,false,true);});
      size_t paths=0;bool truncated=false;for(const auto&c:next)
        paths+=c.alternative.size(),truncated|=c.truncated;
      std::cout<<"      cylinder-points="<<tails<<" paths="<<paths
        <<" truncated="<<(truncated?"yes":"no")<<std::flush;
      for(size_t i=0;i<tails;++i){if(next[i].alternative.empty()){
          std::cout<<"\n柱面中存在任何代表元选择都不能覆盖的点\n"
            <<"结论: CONSTRUCTION_TRANSCRIPTION_INCOMPLETE\n";
          exportExplicitBranches(id,document,part,placement,state_limit,paper_seed?".search":"");return 2;}
        clause.push_back(std::move(next[i]));witness.push_back(std::move(batch[i]));}}
    auto solved=solvePlacementClauses(
      part,clause,placement,csp_node_limit,paper_seed?8:0,true);
    std::cout<<" csp-nodes="<<solved.nodes<<" alternatives="<<solved.alternatives
      <<" solved="<<(solved.solved?"yes":"no")
      <<" limit="<<(solved.limit_reached?"yes":"no")<<'\n'<<std::flush;
    if(!solved.solved){std::cout<<"结论: REPRESENTATIVE_CSP_"
        <<(solved.limit_reached?"LIMIT":"UNSAT")<<'\n';
      if(!solved.limit_reached)std::cout<<"这里只判定已生成的路径约束；不能据此断言原构造无解。\n";
      exportExplicitBranches(id,document,part,placement,state_limit,paper_seed?".search":"");return 3;}
    placement=std::move(solved.placement);
    //CSP 与最终裁判使用两个实现；先逐点交叉检查刚加入的全部反例。
    for(const auto&point:witness){bool covered=false;
      for(size_t block=0;block<part.size()&&!covered;++block)
        covered=construction_frontend::TermPointEvaluator(
          point,placement[block]).contains(part[block]);
      if(!covered)throw std::runtime_error("[placement-csp] 新模型丢失了已加入反例");}
  }
  std::cout<<"结论: REPRESENTATIVE_CSP_INCOMPLETE\n";
  exportExplicitBranches(id,document,part,placement,state_limit,paper_seed?".search":"");return 3;
}

//给一个顶层块选择数字代表元与分支排列；评分直接使用当前绝对空缺的 sub。
//这是确定性建议入口，只有最终全局余量为0时才会成为完整代表元证明。
int searchPlacement(unsigned id,const std::string&label,size_t budget=100000){
  construction_frontend::Document document(constructionSource(id));
  auto root=document.parse();auto labels=document.coverLabels();
  std::vector<construction_frontend::Ptr>part=root->kind==construction_frontend::Kind::Sum?
    root->child:std::vector<construction_frontend::Ptr>{root};
  auto found=std::find(labels.begin(),labels.end(),label);
  if(found==labels.end())throw std::runtime_error("没有这个顶层块: "+label);
  size_t target=(size_t)(found-labels.begin());
  auto prior=[&](regular_lattice::Manager&manager){
    construction_frontend::LatticeMemo memo;auto remainder=manager.one();
    for(size_t i=0;i<target;++i)remainder=manager.subtract(remainder,
      construction_frontend::latticeMemo(part[i],manager,
        construction_frontend::LatticeView::Contribution,memo),1);
    return remainder;};
  //DAG 只共享模式的预处理；每次复制到新位置后，代表元平移可以独立。
  //搜索阶段展开出现位置，最终验证仍在原始共享 DAG 上重放写回的选择。
  if(label=="C44_REPAIR42"){
    std::cout<<id<<" / "<<label<<"：该块由 --upgrade44 的 16 格证书固定；"
      <<"整体平移建议由 --assign 44 负责，不再拆散复制关系。\n";
    return 3;
  }
  auto search_term=construction_frontend::copy(part[target]);
  regular_lattice::Manager guide_manager;auto guide_remainder=prior(guide_manager);
  auto guide=construction_frontend::improveBranchPlacement(search_term,guide_manager,
    guide_remainder,budget,48,10,[](size_t candidates,size_t nodes){
      std::cout<<"  coordinate candidates="<<candidates<<" nodes="<<nodes<<'\n'<<std::flush;},
    construction_frontend::PlacementObjective::RemainingUniverse);
  std::cout<<"  coordinate variables="<<guide.variables<<" candidates="
    <<guide.candidates<<" unmet-mass<="<<std::setprecision(10)
    <<(double)guide.unmet_mass<<'\n'<<std::flush;
  if(guide.found){
    std::cout<<id<<" / "<<label<<"：共享分支指派\n";
    for(size_t i=0;i<guide.order.size();++i){const auto*u=guide.order[i];
      auto at=guide.placement.find(u);if(at==guide.placement.end())continue;
      const char*kind=u->kind==construction_frontend::Kind::Arrow?"arrow":
        u->kind==construction_frontend::Kind::Split?"split":"atom";
      std::cout<<"  "<<kind
        <<' '<<i+1<<" / q="<<(unsigned)u->prime<<" : [";
      for(size_t j=0;j<at->second.size();++j){if(j)std::cout<<',';
        std::cout<<(unsigned)at->second[j];}
      std::cout<<']';if(u->kind==construction_frontend::Kind::Arrow)
        std::cout<<" rec="<<(unsigned)at->second.back();
      std::cout<<'\n';
    }
    std::cout<<"unmet=#0 mass<=0 nodes="<<guide_manager.nodes()
      <<"\n结论: BRANCH_PLACEMENT_FOUND\n";return 0;
  }
  auto frontier=construction_frontend::latticeFrontier(guide_manager,guide.unmet,8);
  std::cout<<id<<" / "<<label<<"：绝对空缺分支建议\n"
    <<"remainder=#"<<guide.unmet<<" mass<="<<(double)guide.unmet_mass
    <<" nodes="<<guide_manager.nodes()<<" reachable="<<frontier.reachable_nodes<<'\n';
  for(const auto&box:frontier.box)std::cout<<"  "<<box<<'\n';
  std::cout<<"\n结论: PLACEMENT_SUGGESTED（需与后续块共同重放）\n";
  return 3;
}

int searchPointPlacement(unsigned id,const std::string&label,size_t samples=2048,
  size_t rounds=3){
  construction_frontend::Document document(constructionSource(id));auto root=document.parse();
  auto labels=document.coverLabels();std::vector<construction_frontend::Ptr>part=
    root->kind==construction_frontend::Kind::Sum?root->child:
      std::vector<construction_frontend::Ptr>{root};
  auto found=std::find(labels.begin(),labels.end(),label);
  if(found==labels.end())throw std::runtime_error("没有这个顶层块: "+label);
  size_t target=(size_t)(found-labels.begin());regular_lattice::Manager manager;
  construction_frontend::LatticeMemo memo;auto remainder=manager.one();
  for(size_t i=0;i<target;++i)remainder=manager.subtract(remainder,
    construction_frontend::latticeMemo(part[i],manager,
      construction_frontend::LatticeView::Contribution,memo),1);
  std::vector<regular_lattice::PadicPoint>point;point.reserve(samples);
  for(uint64_t seed=0;point.size()<samples&&seed<samples*32+1024;++seed){
    regular_lattice::PadicPoint p;p.seed=seed;
    if(regular_lattice::containsPoint(manager,remainder,p))point.push_back(std::move(p));}
  if(point.size()<samples)throw std::runtime_error("当前空缺中的采样点不足");
  auto begin=Clock::now();auto result=construction_frontend::improvePointPlacement(
    part[target],point,rounds,200000,{},[&](size_t round,size_t candidates,size_t covered){
      if(candidates==1||candidates%1000==0)std::cout<<"  round="<<round+1
        <<" candidates="<<candidates<<" covered="<<covered<<'/'<<samples<<'\n'<<std::flush;});
  construction_frontend::LatticeMemo placed_memo;auto contribution=
    construction_frontend::latticeMemo(part[target],manager,
      construction_frontend::LatticeView::Contribution,placed_memo,&result.placement);
  auto after=manager.subtract(remainder,contribution,1);
  std::cout<<id<<" / "<<label<<"：点解释器整块放置\n"
    <<"variables="<<result.variable.size()<<" candidates="<<result.candidates
    <<" sample-hit="<<result.initial_covered<<" -> "<<result.covered<<'/'<<samples
    <<" exact-mass="<<std::setprecision(10)<<(double)manager.massUpper(remainder)
    <<" -> "<<(double)manager.massUpper(after)<<" nodes="<<manager.nodes()
    <<" time="<<seconds(begin)<<" s\n";
  auto frontier=construction_frontend::latticeFrontier(manager,after,8);
  for(const auto&box:frontier.box)std::cout<<"  "<<box<<'\n';
  std::cout<<"结论: POINT_PLACEMENT_SUGGESTED\n";return after?3:0;
}

int suggestConstruction(unsigned id,size_t budget){
  auto begin=Clock::now();construction_frontend::Document document(constructionSource(id));
  auto root=document.parse();auto labels=document.coverLabels();
  std::vector<construction_frontend::Ptr>part=root->kind==construction_frontend::Kind::Sum?
    root->child:std::vector<construction_frontend::Ptr>{root};
  regular_lattice::Manager manager;construction_frontend::LatticeMemo memo;
  std::vector<regular_lattice::Id>base;for(const auto&term:part)base.push_back(
    construction_frontend::latticeMemo(term,manager,
      construction_frontend::LatticeView::Contribution,memo));
  size_t samples=std::clamp<size_t>(budget*128,8192,262144);
  std::cout<<id<<" 构造：模块同步平移，全局采样 "<<samples<<" 点\n";
  std::vector<std::pair<i8,size_t>>coordinate={
    {2,0},{2,1},{2,2},{3,0},{3,1},{5,0},{5,1},{7,0}};
  std::set<size_t>fixed_block;if(id==44)fixed_block.insert(7);
  auto shifted=construction_frontend::improveGlobalShifts(base,manager,5,samples,2,
    coordinate,[&](size_t round,size_t block,i8 q,size_t depth,size_t uncovered){
      if(q==7&&depth==0)std::cout<<"  round="<<round+1<<" block="<<block+1<<" "
        <<(block<labels.size()?labels[block]:"#"+std::to_string(block+1))
        <<" sample-uncovered="<<uncovered<<'/'<<samples<<'\n'<<std::flush;},fixed_block);
  std::cout<<"同步平移证书：\n";for(size_t i=0;i<shifted.shift.size();++i){bool any=false;
    for(const auto&[key,s]:shifted.shift[i])if(s)any=true;
    if(!any)continue;
    std::cout<<"  "<<i+1<<". "<<(i<labels.size()?labels[i]:"#"+std::to_string(i+1));
    for(const auto&[key,s]:shifted.shift[i])if(s)std::cout<<"  p"<<(unsigned)key.first
      <<'['<<key.second<<"]+="<<(unsigned)s;std::cout<<'\n';}
  std::cout<<"采样余量="<<shifted.initial_uncovered<<" -> "<<shifted.uncovered
    <<'/'<<shifted.samples
    <<"；开始精确 sub 重放\n"<<std::flush;
  auto remainder=manager.one();
  for(size_t at=0;at<part.size();++at){auto contribution=base[at];
    for(const auto&[key,s]:shifted.shift[at])if(s){i8 q=key.first;std::vector<i8>permutation(q);
      for(i8 old=0;old<q;++old)permutation[old]=(old+s)%q;
      contribution=manager.permuteBranchesAtDepth(contribution,std::to_string(q),q,
        key.second,permutation);}
    remainder=manager.subtract(remainder,contribution,1);
    std::cout<<"  "<<at+1<<". "<<(at<labels.size()?labels[at]:"#"+std::to_string(at+1))
      <<" exact-mass<="<<std::setprecision(9)<<(double)manager.massUpper(remainder)
      <<" nodes="<<manager.nodes()<<'\n'<<std::flush;
  }
  auto frontier=construction_frontend::latticeFrontier(manager,remainder,8);
  std::cout<<"最终 remainder=#"<<remainder<<" mass<="<<(double)manager.massUpper(remainder)
    <<" reachable="<<frontier.reachable_nodes<<"，用时="<<seconds(begin)<<" s\n";
  for(const auto&box:frontier.box)std::cout<<"  "<<box<<'\n';
  std::cout<<"结论: "<<(remainder?"PLACEMENT_SUGGESTION_INCOMPLETE":
    "EXACT_REPRESENTATIVES_FOUND")<<'\n';
  return remainder?3:0;
}

int constructionStats(unsigned id){
  construction_frontend::Document document(constructionSource(id));auto root=document.parse();
  auto labels=document.coverLabels();std::vector<construction_frontend::Ptr>part=
    root->kind==construction_frontend::Kind::Sum?root->child:
      std::vector<construction_frontend::Ptr>{root};
  std::unordered_map<const construction_frontend::Term*,size_t>count_memo;
  std::unordered_map<const construction_frontend::Term*,long double>mass_memo;
  size_t total=0;std::vector<std::vector<Cone>>block;std::vector<std::string>block_label;
  std::cout<<id<<" 构造：顶层块接口\n";
  for(size_t i=0;i<part.size();++i){
    size_t count=construction_frontend::coneCount(part[i],count_memo);total+=count;
    long double mass=construction_frontend::reciprocalMass(part[i],mass_memo);
    std::cout<<std::setw(2)<<i+1<<". "<<(i<labels.size()?labels[i]:"#"+std::to_string(i+1))
      <<"  families="<<count<<"  mass="<<std::setprecision(8)<<(double)mass<<'\n';
    auto divided=construction_frontend::coneBlocks(part[i]);for(auto&piece:divided){
      block_label.push_back((i<labels.size()?labels[i]:"#"+std::to_string(i+1))+piece.path);
      block.push_back(std::move(piece.cone));}
  }
  auto pairs=construction_frontend::separateBlockPairs(block);
  unsigned long long candidates=0,largest=0;for(const auto&pair:pairs.unresolved){
    largest=std::max(largest,pair.candidates);
    if(candidates>std::numeric_limits<unsigned long long>::max()-pair.candidates)
      candidates=std::numeric_limits<unsigned long long>::max();else candidates+=pair.candidates;
  }
  std::cout<<"总深度族="<<total<<"，顶层块对="<<pairs.total
    <<"，单坐标可分="<<pairs.separated<<"，待联合检查="<<pairs.unresolved.size()
    <<"，候选上界="<<candidates<<"，单对最大="<<largest<<'\n';
  for(size_t k=0;k<std::min<size_t>(12,pairs.unresolved.size());++k){const auto&pair=pairs.unresolved[k];
    std::cout<<"  ? "<<block_label[pair.left]<<" / "<<block_label[pair.right]
      <<" via "<<pair.axis<<" candidates="<<pair.candidates<<'\n';}
  return 0;
}

int contextStats(unsigned id){
  auto audit=construction_frontend::auditContexts(constructionSource(id));
  std::cout<<id<<" 构造：上下文缺口清单（按源文件书写位置，不展开 $）\n"
    <<"定义="<<audit.definitions<<"，cover 可达定义="<<audit.reachable_definitions
    <<"，含 x 的定义="<<audit.x_definitions<<"，唯一 x 位置="<<audit.x_sites
    <<"，已绑定="<<audit.typed_x_sites<<"，未绑定="
    <<audit.x_sites-audit.typed_x_sites<<'\n';
  for(size_t i=0;i<audit.row.size();++i){const auto&row=audit.row[i];
    std::cout<<std::setw(2)<<i+1<<". "<<row.label<<"  closure="<<row.definitions
      <<"  x-sites="<<row.reachable_x_sites;
    if(row.typed_x_sites)std::cout<<"  typed="<<row.typed_x_sites;
    if(row.direct_x_sites)std::cout<<"  direct="<<row.direct_x_sites;
    if(!row.source.empty()){
      std::cout<<"  main=";for(size_t k=0;k<std::min<size_t>(3,row.source.size());++k){
        if(k)std::cout<<',';
        std::cout<<row.source[k].first<<':'<<row.source[k].second;}
    }
    std::cout<<'\n';
  }
  std::cout<<"说明: 每个位置仍需绑定到前序具名子形状；这个清单不把 x 当作全集。\n";
  return 0;
}

int packedStats(unsigned id){
  auto begin=Clock::now();construction_frontend::Document document(constructionSource(id));
  auto root=document.parse();double parsed=seconds(begin);auto packed_begin=Clock::now();
  auto support=construction_frontend::packedCones(root);double generated=seconds(packed_begin);
  auto proof_begin=Clock::now();auto proof=construction_frontend::distinctPacked(support);
  double verified=seconds(proof_begin);
  std::cout<<id<<" packed：axes="<<support.axis.size()<<" families="<<support.rows()
    <<" double-loop="<<(support.double_loop?"yes":"no")<<" minimum="
    <<construction_frontend::minimumPacked(root)<<" distinct="<<(proof.ok?"yes":"no")
    <<" blocks="<<proof.blocks<<" pairs="<<proof.recursive_pairs<<" checked="<<proof.checked;
  if(!proof.ok&&proof.failed_left!=std::numeric_limits<size_t>::max())
    std::cout<<" conflict="<<proof.failed_left<<','<<proof.failed_right;
  std::cout<<"\n解析="<<parsed<<" s，生成="<<generated<<" s，互异="<<verified
    <<" s，总计="<<seconds(begin)<<" s\n";
  if(!proof.ok&&proof.failed_left!=std::numeric_limits<size_t>::max()){
    auto flat=construction_frontend::cones(root);
    for(size_t row:{proof.failed_left,proof.failed_right})if(row<flat.size()){
      std::cout<<"  row "<<row<<": "<<flat[row].from<<" depth=";
      for(const auto&[axis,e]:flat[row].base)if(e)std::cout<<axis<<'^'<<(int)e<<' ';
      std::cout<<" loop=";for(const auto&[axis,e]:flat[row].loop)if(e)std::cout<<axis<<' ';
      std::cout<<'\n';
    }
  }
  return proof.ok?0:2;
}

//44.docx 只在旧构造的三个局部洞内描述置换，没有写出这些洞的
//全局代表元。因此这里严格重放“相对于当前洞”的 plus/sub 恒等式：
//检查外层箭头的入口数、新增分支、x 义务和 42/43 局部分割。这不会
//触发百万深度族的笛卡尔积，也不会把未指定的祖先分支偷换成绝对位置。
int auditUpgrade44(bool verbose=true){
  construction_frontend::Document document(constructionSource(44));document.parse();
  using construction_frontend::Kind;using construction_frontend::Ptr;
  bool ok=1;auto report=[&](const std::string&label,bool passed,const std::string&detail){
    ok&=passed;if(!verbose)return;
    std::cout<<label<<"："<<(passed?"通过":"失败");
    if(!detail.empty())std::cout<<" ("<<detail<<')';
    std::cout<<'\n';};
  auto arrow=[](const Ptr&u,unsigned value,size_t children){
    return u->kind==Kind::Arrow&&u->value==value&&u->child.size()==children;};
  auto same=[](const Ptr&a,const Ptr&b){return a.get()==b.get();};
  auto fixedCopy=[&](const Ptr&u,unsigned value,const Ptr&source){
    return u->kind==Kind::Product&&u->child.size()==2&&
      u->child[0]->kind==Kind::Atom&&u->child[0]->value==value&&
      same(u->child[1],source);};

  //c_m 的一项是“占用一个位置的新覆盖模式”，不是单独等于 1 的盖子。
  //这个小检查器按顺序重放 c 配方：普通 q 复制一个旧位置，q↑ 则
  //把连续 q-1 个旧位置合成一个新位置；文中已覆盖的分支允许宽度只为 1。
  struct Group{size_t count;unsigned value;size_t width,source;bool fixed;};
  auto auditPool=[&](const std::string&prefix,size_t base,size_t total,
      const std::vector<Group>&recipe){
    bool passed=1;size_t out=base+1;
    for(const auto&g:recipe)for(size_t k=0;k<g.count;++k,++out){
      auto u=document.named(prefix+std::to_string(out));
      if(g.fixed)passed&=fixedCopy(u,g.value,
        document.named(prefix+std::to_string(g.source+k)));
      else{
        passed&=arrow(u,g.value,g.width);
        for(size_t j=0;j<g.width&&j<u->child.size();++j)
          passed&=same(u->child[j],document.named(prefix+
            std::to_string(g.source+k*g.width+j)));
      }
    }
    return passed&&out==total+1;
  };
  const std::vector<Group>recipeA{
    {4,3,1,1,1},{2,9,2,1,0},{10,7,1,1,1},{10,49,1,1,0},
    {30,5,1,1,1},{7,25,4,1,0},{6,11,10,1,0},{6,13,12,1,0},
    {4,17,16,1,0},{4,19,18,1,0},{3,23,22,1,0},{3,29,28,1,0},
    {3,31,30,1,0},{2,37,36,1,0},{2,41,40,1,0},{2,43,42,1,0},
    {2,47,46,1,0},{2,53,52,1,0},{1,59,58,1,0},{1,61,60,1,0},
    {1,67,66,1,0},{1,71,70,1,0},{1,73,72,1,0},{1,79,78,1,0}};
  const std::vector<Group>recipeB{
    {3,7,1,1,1},{3,49,1,1,0},{9,5,1,1,1},{9,25,1,1,1},
    {2,125,4,1,0},{29,3,1,1,1},{14,9,2,1,0},{7,11,10,1,0},
    {6,13,12,1,0},{3,17,16,1,0}};
  bool poolA=auditPool("C44_A_",4,112,recipeA);
  bool poolB=auditPool("C44_B_",3,88,recipeB);
  report("97--113 的 c 复制池",poolA,"112 positions");
  report("89 的 c 复制池",poolB,"88 positions");

  auto poolArrow=[&](const std::string&name,unsigned q,const std::string&prefix){
    auto u=document.named(name);bool passed=arrow(u,q,q-1);
    for(size_t i=0;i<u->child.size();++i)
      passed&=same(u->child[i],document.named(prefix+std::to_string(i+1)));
    return passed;};
  for(unsigned q:{97u,101u,103u,107u,109u,113u})
    report("C44_Q"+std::to_string(q),poolA&&poolArrow("C44_Q"+
      std::to_string(q),q,"C44_A_"),std::to_string(q-1)+" slots");
  report("C44_Q89",poolB&&poolArrow("C44_Q89",89,"C44_B_"),"88 slots");

  //旧 7 箭头展开成一个首层 7 分叉和一个带 7 进前缀的 49 箭头。
  //合并书写保留六对输入的共同分支；只删除 7·3·2，并把对应尾换成1。
  auto old7=document.named("O34_MAIN"),new7=document.named("C44_O34_MAIN");
  bool oldShape=arrow(old7,7,6);
  bool sumShape=new7->kind==Kind::Sum&&new7->child.size()==2;
  Ptr first=sumShape?new7->child[0]:Ptr{},tail=sumShape?new7->child[1]:Ptr{};
  bool firstShape=first&&first->kind==Kind::Split&&first->prime==7&&
    first->child.size()==7&&first->child[6]->kind==Kind::Empty;
  bool tailShape=tail&&arrow(tail,49,6)&&tail->power==2;
  bool sharedInputs=firstShape&&tailShape;
  for(size_t i=0;i<6&&sharedInputs;++i){auto input=document.named("C44_O34I_"+
      std::to_string(i+1));sharedInputs&=same(first->child[i],input);
    if(i==2)sharedInputs&=tail->child[i]->kind==Kind::Unit;
    else sharedInputs&=same(tail->child[i],input);}
  bool retainedInputs=oldShape;
  for(size_t i:{0u,1u,3u,4u,5u})if(retainedInputs)
    retainedInputs&=construction_frontend::show(old7->child[i])==
      construction_frontend::show(document.named("C44_O34I_"+std::to_string(i+1)));
  bool oldThird=oldShape&&construction_frontend::show(old7->child[2])==
    construction_frontend::show(construction_frontend::Parser(
      "3(2_{1},2_{11},3↑(1,2))+3_{21}·2_{00}").parse());
  bool newThird=construction_frontend::show(document.named("C44_O34I_3"))==
    construction_frontend::show(construction_frontend::Parser(
      "3(0,2_{11},3↑(1,2))+3_{21}·2_{00}").parse());
  bool expand7=oldShape&&sumShape&&firstShape&&tailShape&&sharedInputs&&
    retainedInputs&&oldThird&&newThird;
  report("§3.4 / 7 箭头局部展开",expand7,
    "7(I1..I6,0)+49↑(I1,I2,1,I4,I5,I6)");
  if(verbose&&!expand7)std::cout<<"  子检查: old="<<oldShape<<" sum="<<sumShape
    <<" first="<<firstShape<<" tail="<<tailShape<<" shared="<<sharedInputs
    <<" retained="<<retainedInputs<<" old-I3="<<oldThird<<" new-I3="<<newThird<<'\n';
  if(verbose&&!oldThird&&oldShape)std::cout<<"  旧 I3: "
    <<construction_frontend::show(old7->child[2])<<'\n';
  if(verbose&&!newThird)std::cout<<"  新 I3: "
    <<construction_frontend::show(document.named("C44_O34I_3"))<<'\n';

  const std::vector<std::pair<std::string,std::string>>smallRepair{
    {"C44_R42_1","49↑·2"},{"C44_R42_2","49↑·3"},
    {"C44_R42_3","49↑·(3·2)"},{"C44_R42_4","49↑·9↑(1,2)"},
    {"C44_R42_5A","49↑·4"},{"C44_R42_5B","49↑·(3·4)"},
    {"C44_R42_6","49↑·5"}};
  bool repairShape=1;for(const auto&[name,text]:smallRepair)
    repairShape&=construction_frontend::show(document.named(name))==
      construction_frontend::show(construction_frontend::Parser(text).parse());
  auto repair=document.named("C44_REPAIR42");
  std::vector<std::string>repairName{"C44_R42_1","C44_R42_2","C44_R42_3",
    "C44_R42_4","C44_R42_5A","C44_R42_5B","C44_R42_6","C44_Q97",
    "C44_Q101","C44_Q103","C44_Q107","C44_Q109","C44_Q113","C44_Q89"};
  repairShape&=repair->kind==Kind::Sum&&repair->child.size()==repairName.size();
  for(size_t i=0;i<repairName.size()&&i<repair->child.size();++i)
    repairShape&=same(repair->child[i],document.named(repairName[i]));
  report("§3.4 / 修补项绑定",repairShape,"7 small + 6 large + 89");

  //在“位置”的有限格中重放 4+2+(2+6+2)。编号 0..3 是前四块，
  //4..5 是第五块的二分，6..15 是第六块的 5×2；模5余4占12,13，
  //模5余0占14,15。每一个格子都绑定到上面已核对的 AST 名称。
  const std::vector<std::pair<std::string,std::vector<unsigned>>>assignment{
    {"C44_R42_1",{0}},{"C44_R42_2",{1}},{"C44_R42_3",{2}},
    {"C44_R42_4",{3}},{"C44_R42_5A",{4}},{"C44_R42_5B",{5}},
    {"C44_R42_6",{12,13}},{"C44_Q97",{6}},{"C44_Q101",{7}},
    {"C44_Q103",{8}},{"C44_Q107",{9}},{"C44_Q109",{10}},
    {"C44_Q113",{11}},{"prior",{14}},{"C44_Q89",{15}}};
  uint32_t occupied=0;bool cellsBound=1;for(const auto&[name,cells]:assignment){
    if(name!="prior")cellsBound&=std::find(repairName.begin(),repairName.end(),name)!=repairName.end();
    uint32_t mask=0;for(unsigned cell:cells){cellsBound&=cell<16;mask|=1u<<cell;}
    cellsBound&=!(occupied&mask);occupied|=mask;
  }
  cellsBound&=occupied==0xffffu;
  report("§3.4 / 16 格逐项绑定",cellsBound,"15 witnesses, disjoint union=0xffff");

  //深度向量是否重复仍由 packed 树层独立精确检查。
  regular_lattice::Manager manager;auto one=manager.one();
  auto pair=[&](regular_lattice::Id a,regular_lattice::Id b){return manager.tree(
    "44:42/parity",2,0,1,{a,b});};
  auto fifth=pair(one,one);
  auto sixth=manager.tree("44:42/mod5",5,0,4,
    {pair(one,one),pair(one,one),pair(one,one),pair(one,one),pair(one,one)});
  auto repair42=manager.tree("44:42/six",6,0,5,{one,one,one,one,fifth,sixth});
  bool closes42=repairShape&&poolA&&poolB&&cellsBound&&repair42==one&&
    manager.subtract(one,repair42,1)==manager.zero();
  report("§3.4 / 模42 位置格",closes42,"4+2+(2+6+2), root=#"+
    std::to_string(repair42));

  //模 43 的纯模分支被删：新式依次保留 I_2,...,I_42，再补一个
  //使用 I_2,...,I_41 的完整 41 箭头，所以仍有 42 个外层位置。
  auto old43=document.named("O314"),new43=document.named("C44_O314");
  bool shape43=arrow(old43,43,42)&&arrow(new43,43,42)&&
    old43->child.front()->kind==Kind::Unit&&arrow(new43->child.back(),41,40);
  for(size_t i=0;i<41&&shape43;++i)
    shape43&=same(new43->child[i],document.named("O314I_"+std::to_string(i+2)));
  for(size_t i=0;i<40&&shape43;++i)
    shape43&=same(new43->child.back()->child[i],
      document.named("O314I_"+std::to_string(i+2)));
  report("§3.14 / 模43 置换",shape43,"41 retained + one 41↑ slot");

  //127 的前 88 个位置必须与旧 89 配方指向同一批 DAG 节点，
  //后 38 个才能是论文所说的前序已覆盖位置。
  auto old89=document.named("O318_89"),new127=document.named("C44_O318_127");
  bool shape127=arrow(old89,89,88)&&arrow(new127,127,126);
  for(size_t i=0;i<88&&shape127;++i)shape127&=same(new127->child[i],old89->child[i]);
  for(size_t i=88;i<126&&shape127;++i)shape127&=new127->child[i]->kind==Kind::Covered;
  report("§3.18 / 89→127",shape127,"88 reused + 38 prior slots");

  if(verbose)std::cout<<"位置格节点="<<manager.nodes()<<"\n结论: "
    <<(ok?"RELATIVE_44_PATCH_VERIFIED":"RELATIVE_44_PATCH_REJECTED")<<'\n';
  return ok?0:2;
}

int exportLean(unsigned id,const std::optional<fs::path>&output){
  auto construction=macro_proof::parse(readExample(std::to_string(id)+".cproof"));
  auto checked=macro_proof::audit(construction);
  if(!checked.ok())throw std::runtime_error(".cproof 未通过，拒绝导出");
  std::string name="Cover"+std::to_string(id),command="--lean "+std::to_string(id);
  std::string source=lean_export::macroCertificate(construction,name,command,
    "depth-support MDD, exact x positions, and concrete global representatives",
    id==44?lean_export::upgrade44RelativeBlock():std::string{});
  if(!output){std::cout<<source;return 0;}
  std::ofstream out(*output,std::ios::binary);if(!out)throw std::runtime_error("无法写入 Lean 文件");
  out<<source;std::cout<<"LEAN_MACRO_CERTIFICATE_EXPORTED: "<<output->string()<<'\n';
  if(id==44)std::cout<<"已包含: 44 相对构造的复制池与三处局部置换。\n";
  std::cout<<"边界: 深度支撑、x 的继承与具体全局代表元不在此 Lean 证书中。\n";
  return 0;
}

struct ConstructionResult{
  bool support=false,macro=false,branch_language=false,relative_patch=true,exact_x=false;
  bool structural()const{return support&&macro&&branch_language&&relative_patch;}
};

ConstructionResult verifyConstruction(unsigned id,bool support_only=false){
  auto all_begin=Clock::now(),stage=all_begin;std::string source=constructionSource(id);
  std::cout<<id<<" 构造：packed 通用证书重放\n[1/6] 解析表达式与共享 DAG..."<<std::flush;
  construction_frontend::Document document(source);auto root=document.parse();auto labels=document.coverLabels();
  std::cout<<" 完成 ("<<std::fixed<<std::setprecision(3)<<seconds(stage)<<" s)\n";

  stage=Clock::now();std::cout<<"[2/6] 单次生成紧凑深度族与回环语言..."<<std::flush;
  auto support=construction_frontend::packedCones(root);auto least=construction_frontend::minimumPacked(root);
  std::cout<<" "<<support.rows()<<" 个族 / "<<support.axis.size()<<" 坐标 ("
    <<seconds(stage)<<" s)\n";

  stage=Clock::now();std::cout<<"[3/6] 并行递归分桶检查深度互异..."<<std::flush;
  auto distinct=construction_frontend::distinctPacked(support);
  std::cout<<" 完成："<<distinct.workers<<" 线程，"<<distinct.blocks<<" 块，"
    <<distinct.separated_pairs<<" 对投影分离，"<<distinct.recursive_pairs
    <<" 对递归检查，叶比较 "<<distinct.checked<<" ("<<seconds(stage)<<" s)\n";

  ConstructionResult result;result.support=distinct.ok&&least==id;
  if(support_only){
    std::cout<<"最小模="<<least<<"，深度族互异="<<(distinct.ok?"通过":"失败")
      <<"\n总用时="<<seconds(all_begin)<<" s\n结论: "
      <<(result.support?"SUPPORT_VERIFIED":"SUPPORT_REJECTED")<<'\n';return result;
  }

  stage=Clock::now();std::cout<<"[4/6] 重放宏模块与统一收尾定理实例..."<<std::flush;
  auto construction=macro_proof::parse(readExample(std::to_string(id)+".cproof"));
  auto certificate=construction_certificate::audit(document,root,construction);
  result.macro=certificate.ok();std::cout<<" 完成 ("<<seconds(stage)<<" s)\n";

  if(id==44){stage=Clock::now();std::cout<<"[4b/6] 重放 44 相对 42 的位置格置换..."<<std::flush;
    result.relative_patch=auditUpgrade44(false)==0;
    std::cout<<(result.relative_patch?" 通过 (":" 失败 (")<<seconds(stage)<<" s)\n";}

  stage=Clock::now();std::cout<<"[5/6] 归纳检查参数化分支语言..."<<std::flush;
  auto branches=construction_frontend::auditPackedBranches(root,support);
  result.branch_language=branches.ok;
  std::cout<<" "<<(branches.ok?"通过":"失败")<<"，unique-nodes="<<branches.unique_nodes
    <<" ("<<seconds(stage)<<" s)\n";

  stage=Clock::now();std::cout<<"[6/6] 检查具名 x / 裸 x=1 的绝对充分义务...\n"<<std::flush;
  auto exact=construction_frontend::auditExactCover(root,labels,[](const auto&row){
    std::cout<<"  "<<row.index<<". "<<row.label<<" x="<<row.x_occurrences
      <<" unmet-root=#"<<row.unmet<<" nodes="<<row.nodes<<'\n'<<std::flush;});
  result.exact_x=exact.obligations&&exact.full&&exact.sub_supported;
  bool structural=result.structural();

  std::cout<<"\n深度族="<<support.rows()<<"，最小模="<<least
    <<"，互异="<<(distinct.ok?"通过":"失败")
    <<"\n分支语言="<<(result.branch_language?"通过":"失败")
    <<"，宏模块="<<(result.macro?"通过":"失败");
  if(id==44)std::cout<<"，44局部置换="<<(result.relative_patch?"通过":"失败");
  std::cout<<"，x 上下文诊断="<<(result.exact_x?"通过":"尚未解除");
  if(exact.failed_part)std::cout<<"（首个未解除项 "<<exact.failed_part<<"："
    <<exact.step.back().label<<"）";
  std::cout<<"\n总用时="<<seconds(all_begin)<<" s\n";
  construction_certificate::report(certificate);
  if(structural&&result.exact_x)std::cout<<"结论: VERIFIED_PARAMETRIC_FINITE_COVER\n";
  else if(structural)std::cout<<"结论: STRUCTURE_VERIFIED_REPRESENTATIVES_PENDING\n"
    <<"说明: 这不是反例；x 的继承形状和未指定分支仍需由指派器给出并重放。\n";
  else std::cout<<"结论: CONSTRUCTION_REJECTED\n";
  return result;
}

ConstructionResult verifyConstructionReference(unsigned id,bool support_only=false){
  auto all_begin=Clock::now(),stage=all_begin;std::string source=constructionSource(id);
  std::cout<<id<<" 构造：通用证书重放\n[1/6] 解析表达式与共享 DAG..."<<std::flush;
  construction_frontend::Document document(source);auto root=document.parse();auto labels=document.coverLabels();
  std::cout<<" 完成 ("<<std::fixed<<std::setprecision(3)<<seconds(stage)<<" s)\n";

  stage=Clock::now();std::cout<<"[2/6] 生成深度支撑..."<<std::flush;
  std::vector<construction_frontend::Ptr>part=root->kind==construction_frontend::Kind::Sum?
    root->child:std::vector<construction_frontend::Ptr>{root};
  std::vector<std::vector<Cone>>blocks;std::vector<std::string>block_labels;size_t families=0;
  i8 least=std::numeric_limits<i8>::max();
  for(size_t i=0;i<part.size();++i){auto divided=construction_frontend::coneBlocks(part[i]);
    for(auto&block:divided){families+=block.cone.size();
      least=std::min(least,construction_frontend::minimum(block.cone));
      block_labels.push_back((i<labels.size()?labels[i]:"#"+std::to_string(i+1))+block.path);
      blocks.push_back(std::move(block.cone));}
  }
  std::cout<<" "<<families<<" 个族 / "<<blocks.size()<<" 块 ("<<seconds(stage)<<" s)\n";

  stage=Clock::now();std::cout<<"[3/6] 并行检查块内，组合检查块间...\n"<<std::flush;
  auto distinct=construction_frontend::distinctMddBlocks(blocks,[&](size_t done,size_t total,
    size_t block,size_t count,size_t nodes,bool ok){
      size_t stride=std::max<size_t>(1,total/20);if(ok&&done%stride&&done!=total)return;
      std::cout<<"  "<<done<<'/'<<total<<" "<<block_labels[block]
        <<" families="<<count<<" nodes="<<nodes<<' '<<(ok?"ok":"冲突")<<'\n'<<std::flush;});
  std::cout<<"[3/6] 完成："<<distinct.workers<<" 线程，单坐标分离 "
    <<distinct.separated_pairs<<" 对，交互扫描 "<<distinct.fallback_pairs
    <<" 对 / "<<distinct.cross_checked<<" 候选，累计 nodes="<<distinct.nodes
    <<" ("<<seconds(stage)<<" s)\n";

  ConstructionResult result;result.support=distinct.ok&&least==id;
  if(support_only){
    std::cout<<"最小模="<<least<<"，深度族互异="<<(distinct.ok?"通过":"失败")
      <<"\n结论: "<<(result.support?"SUPPORT_VERIFIED":"SUPPORT_REJECTED")<<'\n';return result;
  }

  stage=Clock::now();std::cout<<"[4/6] 重放宏模块与统一收尾定理实例..."<<std::flush;
  auto construction=macro_proof::parse(readExample(std::to_string(id)+".cproof"));
  auto certificate=construction_certificate::audit(document,root,construction);
  result.macro=certificate.ok();std::cout<<" 完成 ("<<seconds(stage)<<" s)\n";

  stage=Clock::now();std::cout<<"[5/6] 检查参数化分支语言..."<<std::flush;
  auto branches=construction_frontend::auditBranches(root);
  result.branch_language=branches.ok&&branches.families==families;
  std::cout<<" 完成 ("<<seconds(stage)<<" s)\n";

  stage=Clock::now();std::cout<<"[6/6] 检查具名 x / 裸 x=1 的绝对充分义务...\n"<<std::flush;
  auto exact=construction_frontend::auditExactCover(root,labels,[](const auto&row){
    std::cout<<"  "<<row.index<<". "<<row.label<<" x="<<row.x_occurrences
      <<" unmet-root=#"<<row.unmet<<" nodes="<<row.nodes<<'\n'<<std::flush;});
  result.exact_x=exact.obligations&&exact.full&&exact.sub_supported;
  bool structural=result.structural();

  std::cout<<"\n深度族="<<families<<"，最小模="<<least
    <<"，互异="<<(distinct.ok?"通过":"失败")
    <<"\n分支语言="<<(result.branch_language?"通过":"失败")
    <<"，宏模块="<<(result.macro?"通过":"失败")
    <<"，x 上下文诊断="<<(result.exact_x?"通过":"尚未解除");
  if(exact.failed_part)std::cout<<"（首个未解除项 "<<exact.failed_part<<"："
    <<exact.step.back().label<<"）";
  std::cout<<"\n总用时="<<seconds(all_begin)<<" s\n";
  construction_certificate::report(certificate);
  if(structural&&result.exact_x)
    std::cout<<"结论: VERIFIED_PARAMETRIC_FINITE_COVER\n";
  else if(structural)
    std::cout<<"结论: STRUCTURE_VERIFIED_REPRESENTATIVES_PENDING\n"
      <<"说明: 这不是反例；x 的继承形状和未指定分支仍需由指派器给出并重放。\n";
  else std::cout<<"结论: CONSTRUCTION_REJECTED\n";
  return result;
}

int selfTest(){
  size_t failed=0,total=0;auto expect=[&](bool ok,const std::string&name){
    ++total;std::cout<<(ok?"[PASS] ":"[FAIL] ")<<name<<'\n';failed+=!ok;};
  {using namespace construction_frontend;using Parser=construction_frontend::Parser;
    regular_lattice::Manager manager;
    auto explicit_tail=Parser("2_{11111}2↑").parse(),old_tail=Parser("64↑").parse();
    explicit_branches::Writer writer;writer.add(explicit_tail,{},"S41");auto text=writer.write();
    Document replay(text);
    expect(lattice(explicit_tail,manager)==lattice(old_tail,manager)&&
      lattice(replay.parse(),manager)==lattice(old_tail,manager)&&
      text.find("2_{11111}2↑")!=std::string::npos&&minimumPacked(explicit_tail)==64,
      "原记号相邻因子与明确尾路径保持 64↑ 的类和模深度");}
  {using namespace construction_frontend;using Parser=construction_frontend::Parser;
    auto u=Parser("9↑(12,5)").parse();
    BranchPlacement p;p[u.get()]={1,0,2,0};p[u->child[0].get()]={0,1,2};
    p[u->child[1].get()]={3};explicit_branches::Writer writer;writer.add(u,p,"A");
    Document replay(writer.write());auto out=replay.parse();explicit_branches::requireExplicit(out);
    auto expected=Parser("3_{0}3↑(5_{3},2_{10}·3_{2})").parse();
    regular_lattice::Manager manager;LatticeMemo memo;auto before=latticeMemo(u,manager,
      LatticeView::Contribution,memo,&p);
    auto written=lattice(out,manager),target=lattice(expected,manager);
    regular_lattice::ContainmentSolver solver(manager);
    expect(solver.audit({before},{written}).contained&&solver.audit({written},{before}).contained&&
      solver.audit({before},{target}).contained&&solver.audit({target},{before}).contained,
      "导出保留出口置换、非标准箭头前缀和复合原子的逐坐标路径");}
  {using namespace construction_frontend;using Parser=construction_frontend::Parser;
    auto original=Parser("4").parse();
    auto a=copy(original),b=copy(original);BranchPlacement pa,pb;pa[a.get()]={0,0};pb[b.get()]={1,0};
    explicit_branches::Writer writer;writer.hint(original,"I");writer.add(a,pa,"A");writer.add(b,pb,"B");
    Document replay(writer.write());regular_lattice::Manager manager;
    expect(lattice(replay.named("A"),manager)==lattice(Parser("2_{00}").parse(),manager)&&
      lattice(replay.named("B"),manager)==lattice(Parser("2_{01}").parse(),manager),
      "同一模板不同出现的指定位置分别导出");}
  {using namespace construction_frontend;using Parser=construction_frontend::Parser;
    size_t rejected=0;
    for(const auto&s:{"4","64↑","x","3↑(x,0)"})try{explicit_branches::requireExplicit(Parser(s).parse());}
      catch(const std::exception&){++rejected;}
    try{auto a=Parser("3↑(1,0)").parse();BranchPlacement p;p[a.get()]={2,1,0};
      explicit_branches::Writer writer;writer.add(a,p,"A");}
      catch(const std::exception&){++rejected;}
    try{auto a=Parser("2_{0}").parse();BranchPlacement p;p[a.get()]={1,0};
      explicit_branches::Writer writer;writer.add(a,p,"A");}
      catch(const std::exception&){++rejected;}
    expect(rejected==6,"明确分支拒绝未定位符号、改变递归位和改动已固定路径");}
  {using namespace construction_frontend;using Parser=construction_frontend::Parser;
    auto a=Parser("3↑(1,0)").parse();
    std::vector<Ptr>part{a};regular_lattice::PadicPoint point;point.prefix={{3,{2,1}}};
    auto clause=pointPlacementClause(part,point,100,true,true);
    auto solved=solvePlacementClauses(part,{clause},std::vector<BranchPlacement>(1),1000,0,true);
    bool ok=solved.solved&&solved.placement[0].at(a.get())[2]==2&&
      TermPointEvaluator(point,solved.placement[0]).contains(a);
    CspClause bad;bad.alternative.push_back({{0,0,a.get(),2}});
    auto impossible=solvePlacementClauses(part,{bad},std::vector<BranchPlacement>(1),1000,0,true);
    expect(ok&&!impossible.solved,"自动求解可指定有限出口且不能占用原定义的递归位");}
  {using namespace construction_frontend;using Parser=construction_frontend::Parser;
    Document d(constructionSource(40));regular_lattice::Manager manager;
    auto s43=lattice(d.named("S43"),manager);
    auto s44a=lattice(d.named("S44_INITIAL"),manager),s44b=lattice(d.named("S44_49"),manager);
    auto at=[&](const std::string&s){return lattice(Parser(s).parse(),manager);};
    regular_lattice::ContainmentSolver proof(manager,200000);
    bool fifth=proof.audit({at("2_{110}")},{s43,at("2_{110}·5_{2}·3_{1}3↑(0,1)")}).contained;
    bool inherited=proof.audit({at("5↑(0,0,3_{20},0)")},{s43}).contained;
    bool seventh=proof.audit({at("2_{10}")},{s43,s44a,s44b,
      at("2_{10}·7_{0}·5(1,1,3(1,1,0),1,0)"),
      at("2_{10}·7_{5}·(5_{1}+5_{2}·3_{1})")}).contained;
    bool ninth=proof.audit({at("7↑(0,0,3_{20},0,0,0)")},{s44a,s44b}).contained;
    expect(fifth&&inherited&&seventh&&ninth,
      "论文 §4.3—4.4 指定前缀覆盖目标洞的已填部分及 §4.5 继承的两处 3_{20}");}
  {using namespace construction_frontend;using Parser=construction_frontend::Parser;
    Document d(constructionSource(40));auto root=d.parse();auto labels=d.coverLabels();
    auto part=root->child;std::vector<BranchPlacement>placement(part.size());
    for(size_t i=0;i<8;++i)paper40_branches::assign(part[i],paper40_branches::context(labels[i]),placement[i]);
    regular_lattice::Manager manager;std::vector<regular_lattice::Id>prior;
    for(size_t i=0;i<7;++i){LatticeMemo memo;prior.push_back(latticeMemo(part[i],manager,
      LatticeView::Contribution,memo,&placement[i]));}
    regular_lattice::ContainmentSolver proof(manager,200000);
    bool eleven=proof.audit({lattice(Parser("2_{00}·(3_{0}+3_{20})").parse(),manager)},prior).contained;
    LatticeMemo memo;prior.push_back(latticeMemo(part[7],manager,LatticeView::Contribution,memo,&placement[7]));
    bool thirteen=proof.audit({lattice(Parser("2_{01}·(3_{0}+3_{20})").parse(),manager)},prior).contained;
    expect(eleven&&thirteen,"§4.5—4.6 的明确位置分别闭合两半模 6、18 洞");}
  {using namespace construction_frontend;using Parser=construction_frontend::Parser;
    Document d(constructionSource(40));auto part=d.parse()->child;auto labels=d.coverLabels();
    auto placement=paper40_branches::assign(part,labels);
    regular_lattice::Manager manager;std::vector<regular_lattice::Id>prior;
    auto at=[&](const std::string&s){Document z("cover="+s+";");return lattice(z.parse(),manager);};
    for(size_t i=0;i<14;++i){LatticeMemo memo;prior.push_back(latticeMemo(part[i],manager,
      LatticeView::Contribution,memo,&placement[i]));
      if(i==8){auto cover=prior;cover.push_back(at("(2_{1110}+2_{11110})·"
        "(17_{0}+17_{1}+17↑(repeat(0,15),7_{1}·5_{0}))"));
        regular_lattice::ContainmentSolver proof(manager,200000);
        expect(proof.audit({at("2_{1110}+2_{11110}")},cover).contained,
          "§4.7 的 25↑ 和 7↑ 指定出口覆盖除三个声明缺口外的部分");}
      if(i==9){auto cover=prior;cover.push_back(at("2_{00}·3_{1}·19_{17}"));
        regular_lattice::ContainmentSolver proof(manager,200000);
        expect(proof.audit({at("2_{00}·3_{1}")},cover).contained,
          "§4.8 的省略输入固定在 11 的 6、7、9 位后只留下声明的 19_{17} 洞");}
      if(i==13){auto cover=prior;cover.push_back(at("5↑(0,0,1,0)+37↑(repeat(0,34),1,1)"));
        regular_lattice::ContainmentSolver proof(manager,200000);
        expect(proof.audit({at("2_{00}·3_{21}")},cover).contained,
          "§4.12 指定非连续空位及箭头外前缀后只留下声明的 5、37 分支");}
    }}
  {construction_frontend::Document d("cover=sum(qcm(7↑,2,[1,2,4,8],[1,4]));");
    construction_frontend::Document e("cover=7↑(x,1,x,x,2,x)+7↑(x,4,x,x,8,x);");
    expect(construction_frontend::show(d.parse())==construction_frontend::show(e.parse()),
      "qcm 按列出的不连续分支号固定每组位置");}
  {construction_frontend::Document compact(
      "list A=[1,2,4,8];let B[1:2]=qcm(5↑,2,@A,2);"
      "let C[1:4]=map(7·?,@A);let H=3(0,0,1);"
      "cover=11↑(@B[1:2],@C[2:4],repeat(x{$H},2),,0);");
    construction_frontend::Document explicit_form(
      "let H=3(0,0,1);cover=11↑(5↑(x,x,1,2),5↑(x,x,4,8),"
      "7·2,7·4,7·8,x{$H},x{$H},,0);");
    expect(construction_frontend::show(compact.parse())==
      construction_frontend::show(explicit_form.parse()),
      "简写保持复制组数、切片顺序、x 类型与空位置");}
  {construction_frontend::Document compact(
      "cover=sum(map(101·?,qcm(7↑,2,[1,2,4,8],4)));");
    construction_frontend::Document explicit_form(
      "cover=(101·7↑(x,x,x,x,1,2))+(101·7↑(x,x,x,x,4,8));");
    expect(construction_frontend::show(compact.parse())==
      construction_frontend::show(explicit_form.parse()),"嵌套 qcm/map/sum 保持并式结构");}
  {construction_frontend::Document compact(
      "list A=[@B[2:3],@I[1:2]];list B=[8,1,2];"
      "let I[1:2]=[4,8];cover=5↑(@A);");
    auto expected=construction_frontend::Parser("5↑(1,2,4,8)").parse();
    expect(construction_frontend::show(compact.parse())==construction_frontend::show(expected),
      "输入池前向引用与批量定义保留原下标");}
  {construction_frontend::Document compact("cover=sum(qcm(3,2,[1,2,4,8,16,32]));");
    auto expected=construction_frontend::Parser("3(1,2,4)+3(8,16,32)").parse();
    expect(construction_frontend::show(compact.parse())==construction_frontend::show(expected),
      "qcm 同时支持普通分叉与递归箭头");}
  {const std::vector<std::string>invalid{
      "list A=[@B];list B=[@A];cover=1;",
      "list A=[1,2];cover=3(@A[1:3]);",
      "list A=[1,2];cover=3(@A[0:1]);",
      "cover=3(@I[2:1]);", "cover=3(@missing);",
      "cover=3(qcm(3↑,0,[1,2]));", "cover=3(qcm(3↑,2,[1,2,4]));",
      "let I[1:3]=qcm(3↑,2,[1,2,4,8]);cover=$I_1;",
      "let I[1:2]=[1,2];let I_2=4;cover=$I_1;",
      "cover=3(qcm(3↑,1,[1,2,4]));",
      "cover=3(qcm(6↑,1,[1,2]));",
      "cover=3(map(7·1,[1,2]));", "cover=3(repeat(x,-1));",
      "cover=sum(qcm(7↑,1,[1,2],[0,0]));", "cover=sum(qcm(7↑,1,[1,2],[0,6]));",
      "cover=sum(qcm(7↑,1,[1,2],[0]));",
      "cover=3(repeat(x,0),1);", "list A=[];cover=3(@A,1);",
      "list A=[1,2];cover=3(7·@A,4);",
      "list A=[1,2);cover=1;"};
    size_t rejected=0;for(const auto&s:invalid)try{construction_frontend::Document d(s);d.parse();}
      catch(const std::exception&){++rejected;}
    expect(rejected==invalid.size(),"简写拒绝循环、越界、组数错误、重复定义和超容量输入");}
  {Parser parser(CLASSIC);auto forest=parser.parse();Proof p,q;
    expect(std::holds_alternative<I1>(plus(*forest,&p)),"经典覆盖 plus=1");
    expect(std::holds_alternative<I0>(sub(*forest,&q)),"经典覆盖 sub=0");}
  {construction_frontend::Document valid("cover=2(1,0)+2(x,1);");
    auto audit=construction_frontend::auditExactCover(valid.parse(),valid.coverLabels());
    expect(audit.obligations&&audit.full,"绝对 x 正例");}
  {construction_frontend::Document invalid("cover=2(1,0)+2(1,x);");
    auto audit=construction_frontend::auditExactCover(invalid.parse(),invalid.coverLabels());
    expect(!audit.obligations,"绝对 x 反例");}
  {regular_lattice::Manager manager;
    auto a2=construction_frontend::lattice(construction_frontend::Parser("2").parse(),manager);
    auto a4=construction_frontend::lattice(construction_frontend::Parser("4").parse(),manager);
    auto a8=construction_frontend::lattice(construction_frontend::Parser("8").parse(),manager);
    auto tail=construction_frontend::lattice(construction_frontend::Parser("16^").parse(),manager);
    auto early=manager.plus(manager.plus(a2,a4),a8);
    expect(manager.subtract(a4,a2,1)==a4&&manager.subtract(tail,early,1)==tail,
      "素数幂使用互不相交的递归尾出口");}
  {regular_lattice::Manager manager;
    auto standard=construction_frontend::lattice(construction_frontend::Parser("4").parse(),manager);
    auto explicit_path=construction_frontend::lattice(
      construction_frontend::Parser("2_{11}").parse(),manager);
    auto moved=manager.permuteBranchesAtDepth(standard,"2",2,1,{1,0});
    auto partition=construction_frontend::lattice(
      construction_frontend::Parser("2_{0}+2_{10}+2_{11}").parse(),manager);
    regular_lattice::CoverageSolver solver(manager);
    expect(moved==explicit_path&&solver.audit({partition}).full,"显式路径与逐层分支重标");}
  {auto root=construction_frontend::Parser("2+4+8+16^").parse();
    auto flat=construction_frontend::cones(root);auto divided=construction_frontend::coneBlocks(root,1);
    std::vector<std::vector<Cone>>block;size_t count=0;
    for(auto&piece:divided)count+=piece.cone.size(),block.push_back(std::move(piece.cone));
    expect(count==flat.size()&&construction_frontend::distinctMddBlocks(block).ok,
      "递归分块保持深度族且组合互异");}
  {auto root=construction_frontend::Parser("12+8^·5").parse();
    auto flat=construction_frontend::cones(root);auto packed=construction_frontend::packedCones(root);
    bool same=flat.size()==packed.rows();for(size_t i=0;same&&i<flat.size();++i)
      for(size_t a=0;a<packed.axis.size();++a){Axis axis=std::to_string(packed.axis[a]);
        same&=packed.at(i,a)==get(flat[i].base,axis);
        same&=((packed.loop[i]>>a&1ull)!=0)==(get(flat[i].loop,axis)!=0);}
    expect(same&&construction_frontend::minimumPacked(root)==12&&
      construction_frontend::distinctPacked(packed).ok,"packed 深度锥与参考输出一致");}
  {auto root=construction_frontend::Parser("2+2").parse();auto packed=construction_frontend::packedCones(root);
    expect(!construction_frontend::distinctPacked(packed,1).ok,"packed 检出重复深度族");}
  {auto root=construction_frontend::Parser("2^·(2^)").parse();auto packed=construction_frontend::packedCones(root);
    expect(packed.double_loop&&!construction_frontend::distinctPacked(packed).ok,"packed 检出同坐标双回环");}
  {auto root=construction_frontend::Parser("2+2").parse();
    auto divided=construction_frontend::coneBlocks(root,1);std::vector<std::vector<Cone>>block;
    for(auto&piece:divided)block.push_back(std::move(piece.cone));
    expect(!construction_frontend::distinctMddBlocks(block).ok,"交互扫描检出跨块冲突");}
  {regular_lattice::Manager manager;std::vector<regular_lattice::Id>leaf(5,0);leaf[0]=1;
    auto c=manager.tree("5",5,0,4,leaf);std::vector<regular_lattice::Id>aChild{0,c},bChild{c,0};
    auto a=manager.tree("2",2,1,0,aChild),b=manager.tree("2",2,1,1,bChild);
    auto u=manager.unite({a,b});auto joined=manager.plus(u,b);
    expect(joined==u&&manager.plusCycleFallbacks()>0,
      "递归并集循环保留为精确 Union");}
  {construction_frontend::Document document("let A=5↑(1,2,3,4);let B=5↑(1,2,3,4);cover=$A+$B;");
    expect(document.named("A").get()==document.named("B").get(),"相同模式结构哈希为共享 DAG");}
  {auto audit=construction_frontend::auditContexts(
      "let A=2(x,1);let B=3($A,x,0);cover=$A+$B;");
    expect(audit.x_sites==2&&audit.row.size()==2&&
      audit.row[0].reachable_x_sites==1&&audit.row[1].reachable_x_sites==2,
      "上下文清单按源位置去重并沿引用传播");}
  {construction_frontend::Document good(
      "let A=2(1,0);cover=2($A,0)+2(x{$A},1);");
    construction_frontend::Document bad(
      "let A=2(1,0);let B=2(0,1);cover=2($A,0)+2(x{$B},1);");
    auto yes=construction_frontend::auditExactCover(good.parse(),good.coverLabels());
    auto no=construction_frontend::auditExactCover(bad.parse(),bad.coverLabels());
    expect(yes.obligations&&!no.obligations,"具名 x 子形状按当前祖先路径检查包含");}
  {construction_frontend::Document document(
      "let A=3(1,2,4);let B=drop01($A);let C=shift2($B);cover=$B+$C;");
    auto root=document.parse();const auto&left=root->child[0];
    bool typed=left->kind==construction_frontend::Kind::Split&&left->child.size()==3&&
      left->child[0]->kind==construction_frontend::Kind::Covered&&
      left->child[1]->kind==construction_frontend::Kind::Covered&&
      !left->child[0]->child.empty()&&!left->child[1]->child.empty()&&
      nakedCoveredTerms(root).empty();
    expect(typed,"drop01 保留低二进出口作为派生 x 的证明类型");}
  {construction_frontend::Document document(
      "let H=4;let B=3(x,x{$H},1);let C=within($B,$H);cover=$C;");
    auto root=document.parse();bool typed=root->kind==construction_frontend::Kind::Split&&
      root->child.size()==3&&root->child[0]->reference=="H"&&
      root->child[1]->reference=="H"&&!root->child[0]->child.empty()&&
      !root->child[1]->child.empty()&&root->child[0]->bound_reference&&
      !root->child[1]->bound_reference&&nakedCoveredTerms(root).empty();
    expect(typed,"within 只为裸 x 补入环境证明类型");}
  {construction_frontend::Document document("let H=2(x,1);cover=x{$H};");
    auto root=document.parse();
    expect(coveredTerms(root).size()==1&&nakedCoveredTerms(root).empty(),
      "x 的证明注解不递归产生新义务");}
  {auto prior=construction_frontend::Parser("1").parse();
    auto current=construction_frontend::Parser("2(x,0)").parse();
    current->fixed_placement=true;
    std::vector<construction_frontend::Ptr>part{prior,current};
    std::vector<construction_frontend::BranchPlacement>placement(2);
    auto naked=nakedCoveredTerms(current);auto audit=
      solveNakedFromPrior(part,1,naked,placement,1000,false,false);
    expect(audit.solved&&placement[1].contains(current.get()),
      "裸 x 匹配器为固定祖先补入标准置换");}
  {auto term=construction_frontend::Parser("5↑(1,2,3↑(1,2),4)+8·3").parse();
    regular_lattice::Manager manager;auto root=construction_frontend::lattice(term,manager);
    construction_frontend::BranchPlacement placement;bool same=true;
    for(uint64_t seed=0;seed<256&&same;++seed){regular_lattice::PadicPoint point;point.seed=seed;
      bool lattice_yes=regular_lattice::containsPoint(manager,root,point);
      bool term_yes=construction_frontend::TermPointEvaluator(point,placement).contains(term);
      same=lattice_yes==term_yes;}
    expect(same,"AST 点解释器与正则格成员关系一致");}
  {auto term=construction_frontend::Parser("64↑").parse();auto variable=
      construction_frontend::placementVariables(term);
    construction_frontend::BranchPlacement placement;
    placement[variable.front()]={0,1,0,1,1,0,1};regular_lattice::Manager manager;
    construction_frontend::LatticeMemo memo;auto root=construction_frontend::latticeMemo(
      term,manager,construction_frontend::LatticeView::Contribution,memo,&placement);
    bool same=true;for(uint64_t seed=0;seed<256&&same;++seed){
      regular_lattice::PadicPoint point;point.seed=seed;
      same=regular_lattice::containsPoint(manager,root,point)==
        construction_frontend::TermPointEvaluator(point,placement).contains(term);}
    expect(same,"高次箭头非恒定前缀按外到内解释");}
  {regular_lattice::Manager manager;
    auto full=construction_frontend::lattice(
      construction_frontend::Parser("2_{0}+2_{1}").parse(),manager);
    regular_lattice::CoverageSolver yes(manager);auto complete=yes.audit({full});
    auto half=construction_frontend::lattice(
      construction_frontend::Parser("2_{0}").parse(),manager);
    regular_lattice::CoverageSolver no(manager);auto incomplete=no.audit({half});
    expect(complete.full&&!incomplete.full&&
      !regular_lattice::containsPoint(manager,half,incomplete.witness),
      "余因子裁判证明全集并返回非覆盖见证");}
  {regular_lattice::Manager manager;
    auto left=construction_frontend::lattice(
      construction_frontend::Parser("2_{0}").parse(),manager);
    auto right=construction_frontend::lattice(
      construction_frontend::Parser("2_{0}+2_{10}").parse(),manager);
    regular_lattice::ContainmentSolver yes(manager);auto contained=yes.audit({left},{right});
    regular_lattice::ContainmentSolver no(manager);auto missing=no.audit({right},{left});
    expect(contained.contained&&!missing.contained&&
      regular_lattice::containsPoint(manager,right,missing.witness)&&
      !regular_lattice::containsPoint(manager,left,missing.witness),
      "余因子裁判精确证明包含并返回差集见证");}
  {regular_lattice::Manager manager;
    auto half=construction_frontend::lattice(
      construction_frontend::Parser("2_{0}").parse(),manager);
    regular_lattice::ContainmentMassSolver solver(manager);
    auto mass=solver.audit({manager.one()},{half});
    expect(std::abs(mass.mass-.5L)<1e-15L,"余因子状态方程计算差集测度");}
  {auto term=construction_frontend::Parser("2").parse();
    std::vector<regular_lattice::PadicPoint>point(2);for(auto&p:point){p.random_tail=0;p.set(2,0,1);}
    auto placed=construction_frontend::improvePointPlacement(term,point,2,100);
    expect(placed.covered==point.size(),"点放置器恢复数字原子的分支");}
  {auto parsed=rings::parse("Z[i]:(1+i)*{0}+(1+i)*{1}");
    auto cover=box_frontends::fromRing(parsed);auto audit=finite_box::referenceAudit(cover);
    expect(!audit.depth_unique,"整环同模剩余类不互异");}
  for(unsigned id:{40u,42u,43u,44u})try{
    construction_frontend::Document document(constructionSource(id));auto root=document.parse();
    auto proof=macro_proof::parse(readExample(std::to_string(id)+".cproof"));
    expect(root&&macro_proof::audit(proof).ok(),std::to_string(id)+" 通用入口");
  }catch(const std::exception&e){std::cout<<"[FAIL] "<<id<<": "<<e.what()<<'\n';++failed;++total;}
  std::cout<<"自测: "<<(failed?"FAILED":"PASSED")<<" ("<<(total-failed)<<'/'<<total<<")\n";
  return failed?2:0;
}

std::string input(const std::string&example=""){
  std::cout<<"输入一行；@路径读取文件；直接回车使用内置例子。\n> ";
  std::string line;std::getline(std::cin,line);if(line.empty())return example;
  if(line.front()=='@')return readFile(line.substr(1));
  return line;
}

void clearScreen(){
#ifdef _WIN32
  std::system("cls");
#else
  std::cout<<"\033[2J\033[H";
#endif
}

void pause(){
  std::cout<<"\n按任意键继续..."<<std::flush;
#ifdef _WIN32
  _getch();
#else
  std::cin.get();
#endif
}

void help(const std::string&name){
  std::cout<<"用法:\n"
    <<"  "<<name<<" --verify-file PATH\n"
    <<"  "<<name<<" --proof-file PATH\n"
    <<"  "<<name<<" --construction 40|42|43|44\n"
    <<"  "<<name<<" --exact 40|42|43|44\n"
    <<"  "<<name<<" --exact-sub 40|42|43|44\n"
    <<"  "<<name<<" --cover-exact 40|42|43|44 [STATE_LIMIT]\n"
    <<"  "<<name<<" --placement-mass 40|42|43|44 [STATE_LIMIT]\n"
    <<"  "<<name<<" --obligations-exact 40|42|43|44 [STATE_LIMIT]\n"
    <<"  "<<name<<" --construct-context 40|42|43|44 [WITNESSES] [ROUNDS] [BACKGROUND]\n"
    <<"  "<<name<<" --construct-reps 40|42|43|44 [WITNESSES] [ROUNDS] [BACKGROUND]\n"
    <<"  "<<name<<" --diagnose-x 40|42|43|44 BLOCK\n"
    <<"  "<<name<<" --solve-x 40|42|43|44 BLOCK [CSP_NODES]\n"
    <<"  "<<name<<" --solve-reps 40|42|43|44 [WITNESSES] [PATHS] [CSP_NODES]\n"
    <<"  "<<name<<" --export-branches 40|42|43|44 [STATE_LIMIT]\n"
    <<"  "<<name<<" --paper-branches 40 [STATE_LIMIT]\n"
    <<"  "<<name<<" --solve-paper-reps 40 [WITNESSES] [PATHS] [CSP_NODES]\n"
    <<"  "<<name<<" --verify-branches PATH [STATE_LIMIT]\n"
    <<"  "<<name<<" --place 40|42|43|44 BLOCK [BUDGET]\n"
    <<"  "<<name<<" --place-point 40|42|43|44 BLOCK [SAMPLES] [ROUNDS]\n"
    <<"  "<<name<<" --assign 40|42|43|44 [SAMPLE_SCALE]\n"
    <<"  "<<name<<" --stats 40|42|43|44\n"
    <<"  "<<name<<" --contexts 40|42|43|44\n"
    <<"  "<<name<<" --packed 40|42|43|44\n"
    <<"  "<<name<<" --upgrade44\n"
    <<"  "<<name<<" --support 40|42|43|44\n"
    <<"  "<<name<<" --support-reference 40|42|43|44\n"
    <<"  "<<name<<" --macro 40|42|43|44\n"
    <<"  "<<name<<" --lean 40|42|43|44 [PATH]\n"
    <<"  "<<name<<" --ring EXPR\n"
    <<"  "<<name<<" --free \"2 5 5 9 13 13\"\n"
    <<"  "<<name<<" --box-file PATH\n"
    <<"  "<<name<<" --suggest-box PATH\n"
    <<"  "<<name<<" --test\n";
}

int menu(){
  for(;;){clearScreen();std::cout<<"Covering / 主菜单\n\n"
    <<"1. 验证递归表达式\n2. 展示 plus/sub\n3. 验证 40 / 42 / 43 / 44\n"
    <<"4. 整环剩余类\n5. 自由 p 叉树\n6. 有限 Box\n7. 运行自测\n8. 帮助\n9. 退出\n\n> ";
    std::string choice;std::getline(std::cin,choice);if(choice=="9"||std::cin.eof())return 0;
    clearScreen();try{
      int code=0;
      if(choice=="1"){std::cout<<"Covering / 递归表达式\n\n";code=verifyExpression(input(BASELINE));}
      else if(choice=="2"){std::cout<<"Covering / plus-sub\n\n";code=proveExpression(input(CLASSIC));}
      else if(choice=="3"){std::cout<<"Covering / 构造证书\n\n输入 40、42、43 或 44：";
        std::string id;std::getline(std::cin,id);auto r=verifyConstruction((unsigned)std::stoul(id));
        code=r.structural()?(r.exact_x?0:3):2;}
      else if(choice=="4"){std::cout<<"Covering / 整环\n\n";code=verifyExpression(input("Z[i]:(1+i)*{0}+(1+i)*{1}"));}
      else if(choice=="5"){std::cout<<"Covering / 自由树\n\n";code=verifyFree(input("2 5 5 9 13 13"));}
      else if(choice=="6"){std::cout<<"Covering / 有限 Box\n\n";code=verifyFiniteBox(input(readExample("finite_classic.box")));}
      else if(choice=="7"){std::cout<<"Covering / 自测\n\n";code=selfTest();}
      else if(choice=="8"){help("covering");}
      else{std::cout<<"未知模式\n";code=2;}
      (void)code;
    }catch(const std::exception&e){std::cout<<"处理失败: "<<e.what()<<'\n';}
    pause();
  }
}

int main(int argc,char**argv){
  try{
    executable_dir=executablePath(argv[0]).parent_path();if(argc==1)return menu();
    std::string op=argv[1];auto need=[&](int n){if(argc<=n)throw std::runtime_error(op+" 缺少参数");};
    //MinGW 在含中文的安装路径上把 wide path 转回当前窄字节会抛异常。
    //帮助页只需稳定的命令名，不必读取 argv[0] 的编码。
    if(op=="--help"||op=="-h"){help("covering");return 0;}
    if(op=="--test")return selfTest();
    if(op=="--baseline")return verifyExpression(BASELINE);
    if(op=="--classic")return proveExpression(CLASSIC);
    if(op=="--verify-file"||op=="--file"){need(2);return verifyExpression(readFile(argv[2]));}
    if(op=="--proof-file"){need(2);return proveExpression(readFile(argv[2]));}
    if(op=="--ring"){need(2);return verifyExpression(argv[2]);}
    if(op=="--free"){need(2);return verifyFree(argv[2]);}
    if(op=="--box-file"){need(2);return verifyFiniteBox(readFile(argv[2]));}
    if(op=="--suggest-box"){need(2);return verifyFiniteBox(readFile(argv[2]),true);}
    if(op=="--construction"){need(2);unsigned id=std::stoul(argv[2]);auto r=verifyConstruction(id);
      return r.structural()?(r.exact_x?0:3):2;}
    if(op=="--exact"){need(2);return verifyExact(std::stoul(argv[2]));}
    if(op=="--exact-sub"){need(2);return verifyExactSub(std::stoul(argv[2]));}
    if(op=="--cover-exact"){need(2);size_t limit=argc>3?std::stoull(argv[3]):2000000;
      return verifyExactCoverage(std::stoul(argv[2]),limit);}
    if(op=="--placement-mass"){need(2);size_t limit=argc>3?std::stoull(argv[3]):2000000;
      return reportPlacementMass(std::stoul(argv[2]),limit);}
    if(op=="--obligations-exact"){need(2);size_t limit=argc>3?std::stoull(argv[3]):2000000;
      return verifyExactObligations(std::stoul(argv[2]),limit);}
    if(op=="--construct-context"){need(2);size_t witnesses=argc>3?std::stoull(argv[3]):512;
      size_t rounds=argc>4?std::stoull(argv[4]):3;
      size_t background=argc>5?std::stoull(argv[5]):512;
      return constructContextRepresentatives(std::stoul(argv[2]),witnesses,rounds,background);}
    if(op=="--construct-reps"){need(2);size_t witnesses=argc>3?std::stoull(argv[3]):512;
      size_t rounds=argc>4?std::stoull(argv[4]):3;
      size_t background=argc>5?std::stoull(argv[5]):2048;
      return constructRepresentatives(std::stoul(argv[2]),witnesses,rounds,background);}
    if(op=="--diagnose-x"){need(3);return diagnoseNakedBlock(
      std::stoul(argv[2]),argv[3]);}
    if(op=="--solve-x"){need(3);size_t nodes=argc>4?std::stoull(argv[4]):20000000;
      return diagnoseNakedBlock(std::stoul(argv[2]),argv[3],2000000,true,nodes);}
    if(op=="--solve-reps"){need(2);size_t witnesses=argc>3?std::stoull(argv[3]):1024;
      size_t paths=argc>4?std::stoull(argv[4]):8192;
      size_t nodes=argc>5?std::stoull(argv[5]):2000000;
      return solveRepresentatives(std::stoul(argv[2]),witnesses,paths,nodes);}
    if(op=="--export-branches"){need(2);size_t limit=argc>3?std::stoull(argv[3]):2000000;
      return exportCurrentBranches(std::stoul(argv[2]),limit);}
    if(op=="--paper-branches"){need(2);if(std::stoul(argv[2])!=40)
        throw std::runtime_error("当前论文位置表只录入 40");
      size_t limit=argc>3?std::stoull(argv[3]):2000000;return specifyPaper40Branches(limit);}
    if(op=="--solve-paper-reps"){need(2);size_t witnesses=argc>3?std::stoull(argv[3]):16;
      size_t paths=argc>4?std::stoull(argv[4]):2048;
      size_t nodes=argc>5?std::stoull(argv[5]):100000;
      return solveRepresentatives(std::stoul(argv[2]),witnesses,paths,nodes,200000,true);}
    if(op=="--verify-branches"){need(2);size_t limit=argc>3?std::stoull(argv[3]):2000000;
      return verifyExplicitBranches(argumentPath(2,argv),limit);}
    if(op=="--place"){need(3);size_t budget=argc>4?std::stoull(argv[4]):100000;
      return searchPlacement(std::stoul(argv[2]),argv[3],budget);}
    if(op=="--place-point"){need(3);size_t samples=argc>4?std::stoull(argv[4]):2048;
      size_t rounds=argc>5?std::stoull(argv[5]):3;
      return searchPointPlacement(std::stoul(argv[2]),argv[3],samples,rounds);}
    if(op=="--assign"){need(2);size_t budget=argc>3?std::stoull(argv[3]):64;
      return suggestConstruction(std::stoul(argv[2]),budget);}
    if(op=="--stats"){need(2);return constructionStats(std::stoul(argv[2]));}
    if(op=="--contexts"){need(2);return contextStats(std::stoul(argv[2]));}
    if(op=="--packed"){need(2);return packedStats(std::stoul(argv[2]));}
    if(op=="--upgrade44")return auditUpgrade44();
    if(op=="--support"){need(2);return verifyConstruction(std::stoul(argv[2]),true).support?0:2;}
    if(op=="--support-reference"){need(2);return verifyConstructionReference(std::stoul(argv[2]),true).support?0:2;}
    if(op=="--macro"){need(2);return verifyMacro(std::stoul(argv[2]));}
    if(op=="--lean"){need(2);std::optional<fs::path>path;
      if(argc>3)path=argv[3];
      return exportLean(std::stoul(argv[2]),path);}
    //短别名只指向同一个通用入口，不再有 40/42/43/44 专用程序。
    if(op=="--40"||op=="--42"||op=="--43"||op=="--44"){
      unsigned id=(unsigned)std::stoul(op.substr(2));auto r=verifyConstruction(id);
      return r.structural()?(r.exact_x?0:3):2;}
    throw std::runtime_error("未知命令: "+op);
  }catch(const std::exception&e){std::cerr<<"处理失败: "<<e.what()<<'\n';return 1;}
}
