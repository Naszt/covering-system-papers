// Stdin is the entire .nrec file. No assumptions, test terms or table reductions.
#define main original_fixed_cover_main
#include "verify_fixed_cover.cpp"
#undef main
#include <cstdint>
using namespace fixed_cover;

// All exponents are retained. Id 0 is the empty set and 1 is {1}.
// Split by the largest prime with a possible positive exponent. The last
// child covers its index and all larger exponents. Skipped exponents are 0.
struct Exponents {
    using Row = std::vector<Id>;
    using Key = std::pair<Prime,Row>;
    std::vector<Key> rows{{0,{}},{0,{}}};
    std::map<Key,Id> intern;
    std::map<std::pair<Id,Id>,Id> sums;
    std::map<std::tuple<Prime,Id,bool>,Id> shifts;
    std::map<Id,Id> saved{{0,0},{1,1}};
    std::map<Id,uint64_t> counts{{0,0},{1,1}};
    std::map<Id,unsigned> minima{{0,46},{1,1}};
    std::set<Prime> primes;
    Id node(Prime p, Row v) {
        while (v.size()>1 && v.back()==v[v.size()-2]) v.pop_back();
        if (v.size()==1 && !v[0]) return 0;
        if (v.size()==2 && !v.back()) return v[0];
        auto [it,created]=intern.try_emplace({p,std::move(v)},rows.size());
        if (created) rows.push_back(it->first);
        return it->second;
    }
    Row at(Prime p, Id u) const {
        if (rows.at(u).first==p) return rows[u].second;
        return {u,0};
    }
    Id disjoint(Id a, Id b) {
        if (!a || !b) return a+b;
        if (a==b) throw std::runtime_error("repeated modulus");
        if (a>b) std::swap(a,b);
        auto key=std::make_pair(a,b);
        if (sums.contains(key)) return sums.at(key);
        Prime p=std::max(rows[a].first,rows[b].first);
        Row x=at(p,a),y=at(p,b);
        size_t m=std::max(x.size(),y.size());
        Id lastx=x.back(), lasty=y.back();
        x.resize(m,lastx);
        y.resize(m,lasty);
        for(size_t j=0;j<m;++j) x[j]=disjoint(x[j],y[j]);
        return sums[key]=node(p,std::move(x));
    }
    Id raise(Prime p, Id u, bool arrow) {
        if (!u) return 0;
        auto key=std::make_tuple(p,u,arrow);
        if (shifts.contains(key)) return shifts.at(key);
        auto [r,v]=rows.at(u);
        Id result;
        if (r>p) {
            for (auto& x:v) x=raise(p,x,arrow);
            result=node(r,std::move(v));
        } else if (r==p) {
            if (arrow) throw std::runtime_error("axis below its own arrow");
            v.insert(v.begin(),0);
            result=node(p,std::move(v));
        } else result=node(p,arrow ? Row{0,u} : Row{0,u,0});
        return shifts[key]=result;
    }
    Id check(const Graph& g, Id i) {
        if (saved.contains(i)) return saved.at(i);
        const auto& n=g.nodes.at(i);
        Id u=0;
        uint64_t count=0;
        for (auto c:n.children) if (c) {
            u=disjoint(u,check(g,c));
            if (UINT64_MAX-count<counts.at(c)) throw std::overflow_error("family count");
            count+=counts.at(c);
        }
        counts[i]=count;
        if (n.form!=Form::Sum) {
            if (!isPrime(n.prime)) throw std::runtime_error("nonprime axis");
            primes.insert(n.prime);
            u=raise(n.prime,u,n.form==Form::Arrow);
        }
        return saved[i]=u;
    }
    // Minimum product, saturated above 45.
    unsigned minimum(Id u) {
        if (minima.contains(u)) return minima.at(u);
        const auto& [p,v]=rows.at(u);
        unsigned m=46, power=1;
        for (auto x:v) {
            m=std::min(m,power*minimum(x));
            power=std::min<unsigned>(46,power*std::min<Prime>(46,p));
        }
        return minima[u]=m;
    }
};

// Read the exact .nrec on stdin. There are no extra summands.
int main() try {
    std::string source{std::istreambuf_iterator<char>(std::cin), {}};
    if (!recursive_script::read(source,false).complete())
        throw std::runtime_error("unresolved assumptions");
    cf::Document document(source);
    auto term=document.parse();
    explicit_branches::requireExplicit(term);
    Graph graph;
    Id root=graph.build(term);
    auto parts=graph.nodes.at(root).children;
    if (graph.nodes[root].form!=Form::Sum || parts.size()<=52)
        throw std::runtime_error("expected the complete root sum");
    {
        Exponents check;
        Id support=check.check(graph,root);
        auto m=check.minimum(support);
        if (m!=45 || *check.primes.rbegin()!=359 || !isPrime(367))
            throw std::runtime_error("wrong minimum or primes");
        uint64_t large=0;
        for(size_t j=3;j<52;++j) large+=check.counts.at(parts[j]);
        auto all=check.counts.at(root);
        std::cout<<"blocks="<<parts.size()<<" low="<<all-large<<" high="<<large
                 <<" depth_families="<<all<<" exponent_nodes="<<check.rows.size()<<std::endl;
        std::cout<<"minimum="<<m<<" moduli_distinct=yes max_prime=359 fresh_prime=367"<<std::endl;
    }
    MissFormula formula(graph,root);
    std::cout<<"variables="<<formula.variables<<" clauses="<<formula.clauses.size()<<std::endl;
    CheckedSat solver(formula.variables,formula.clauses);
    if (solver.satisfiable()) {
        std::cout<<"UNCOVERED_POINT"<<std::endl;
        return 1;
    }
    std::cout<<"checked_RUP_lemmas="<<solver.checked_lemmas<<" FULL_ON_FINITE_EXITS"<<std::endl;
    return 0;
} catch (const std::exception& e) {
    std::cerr<<"ERROR: "<<e.what()<<std::endl;
    return 2;
}
