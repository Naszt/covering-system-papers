// Check a fully specified .nrec union on all words that exit on each prime
// infinitely often. See the paper for the finite quotient and completion.
#include "../../src/explicit_branches.hpp"
#include "fixed_cover_sat.hpp"
#ifdef _WIN32
#include <windows.h>
#include <shellapi.h>
#endif

namespace fixed_cover {
namespace cf = construction_frontend;
using Prime = decltype(cf::Term::prime);
using Id = size_t;
enum class Form { Empty, Unit, Sum, Split, Arrow };

struct Node {
    Form form;
    Prime prime;
    std::vector<Id> children;
    std::set<Prime> axes;
};

// A product grafts a continuation at every unit leaf. Even identical children
// of a split consume a digit before the continuation is read.
class Graph {
    std::map<std::pair<const cf::Term*,Id>,Id> cache;
public:
    std::vector<Node> nodes{{Form::Empty,0,{},{}},{Form::Unit,0,{},{}}};
    Id build(const cf::Ptr &term, Id continuation = 1) {
        if (!continuation || term->kind == cf::Kind::Empty) return 0;
        if (term->kind == cf::Kind::Unit) return continuation;
        auto key = std::make_pair(term.get(), continuation);
        if (auto found = cache.find(key); found != cache.end()) return found->second;
        Id result;
        if (term->kind == cf::Kind::Product) {
            result = continuation;
            for (auto it = term->child.rbegin(); it != term->child.rend(); ++it)
                result = build(*it, result);
        } else {
            Node n{Form::Sum,0,{},{}};
            if (term->kind == cf::Kind::Split || term->kind == cf::Kind::Arrow) {
                n.form = term->kind == cf::Kind::Arrow ? Form::Arrow : Form::Split;
                n.prime = term->prime;
                n.axes.insert(n.prime);
            } else if (term->kind != cf::Kind::Sum) {
                throw std::logic_error("expected an explicit term");
            }
            for (const auto &t : term->child) {
                Id id = build(t, continuation);
                n.children.push_back(id);
                n.axes.insert(nodes[id].axes.begin(), nodes[id].axes.end());
            }
            if (n.prime) n.children.resize(n.prime - (n.form == Form::Arrow), 0);
            result = nodes.size();
            nodes.push_back(std::move(n));
        }
        cache.emplace(key, result);
        return result;
    }
};

struct Cursor {
    size_t run = 0, skipped = 0;
    auto operator<=>(const Cursor &) const = default;
};
using Positions = std::map<Prime,Cursor>;
using Run = std::pair<Prime,size_t>;
using Threshold = std::tuple<Prime,size_t,size_t>;

class MissFormula {
    const Graph &graph;
    std::map<std::pair<Id,Positions>,int> cache;
    std::map<Run,std::vector<int>> exits;
    std::map<Threshold,int> thresholds;

    // R(p,j,k) means that run j has more than k copies of p-1.
    int longer(Prime p, size_t j, size_t k) {
        auto key = Threshold{p,j,k};
        if (auto it = thresholds.find(key); it != thresholds.end()) return it->second;
        int literal = ++variables;
        thresholds.emplace(key, literal);
        if (k) {
            int previous = longer(p,j,k-1);
            clauses.push_back({-literal,previous});
        }
        return literal;
    }
    const std::vector<int> &exitDigits(Prime p, size_t j) {
        auto [it, inserted] = exits.try_emplace({p,j});
        auto &row = it->second;
        if (inserted) {
            if (p == 2) row.push_back(1);
            else {
                for (Prime i = 0; i < p-1; ++i) row.push_back(++variables);
                // At least one. If several are true, each marked exit is
                // required to miss; choosing any one gives a concrete word.
                clauses.push_back(row);
            }
        }
        return row;
    }
    int miss(Id id, Positions pos) {
        if (id < 2) return id == 0 ? 1 : -1;
        const Node &n = graph.nodes[id];
        std::erase_if(pos, [&](const auto &x){ return !n.axes.contains(x.first); });
        auto key = std::make_pair(id,pos);
        if (auto found = cache.find(key); found != cache.end()) return found->second;
        int gate = ++variables;
        cache.emplace(std::move(key), gate);
        if (n.form == Form::Sum) {
            for (Id c : n.children) {
                int child = miss(c,pos);
                clauses.push_back({-gate,child});
            }
            return gate;
        }
        Prime p = n.prime;
        Cursor cursor = pos[p];
        const auto &digits = exitDigits(p,cursor.run);
        int repeated = 0;
        if (n.form == Form::Split) {
            repeated = longer(p,cursor.run,cursor.skipped);
            ++pos[p].skipped;
            int child = miss(n.children.back(),pos);
            if (child != 1) clauses.push_back({-gate,-repeated,child});
        }
        pos[p] = {cursor.run+1,0};
        for (Prime d = 0; d < p-1; ++d) {
            int child = miss(n.children[d],pos);
            if (child == 1) continue;
            Clause clause{-gate};
            if (repeated) clause.push_back(repeated);
            if (p > 2) clause.push_back(-digits[d]);
            if (child != -1) clause.push_back(child);
            clauses.push_back(std::move(clause));
        }
        return gate;
    }

    // A miss gate occurs negatively only at the head of its defining clauses.
    // With just one definition (-g or D), every positive use can read D
    // directly. For any point assignment g may then be chosen equal to D.
    void inlineSingleClauses() {
        std::vector<bool> isGate(variables+1), replaced(variables+1);
        for (const auto &[key,gate] : cache) isGate[gate] = true;
        std::vector<size_t> count(variables+1);
        for (const auto &c : clauses)
            if (c.front() < 0 && isGate[-c.front()]) ++count[-c.front()];
        std::vector<Clause> expansion(variables+1);
        auto append = [&](Clause &out, int literal) {
            if (literal > 0 && replaced[literal]) {
                const Clause &body = expansion[literal];
                out.insert(out.end(),body.begin(),body.end());
            } else out.push_back(literal);
        };
        // miss() emits child definitions before the parent uses them.
        for (const Clause &c : clauses) {
            int head = c.front();
            if (head >= 0 || count[-head] != 1) continue;
            Clause body;
            for (size_t j=1; j<c.size(); ++j) append(body,c[j]);
            if (body.size() <= 12) { // leave larger shared disjunctions factored
                expansion[-head] = std::move(body);
                replaced[-head] = true;
            }
        }
        std::vector<Clause> reduced;
        for (const Clause &c : clauses) {
            if (c.front() < 0 && replaced[-c.front()]) continue;
            Clause row;
            for (int literal : c) append(row,literal);
            reduced.push_back(std::move(row));
        }
        clauses = std::move(reduced);
    }
public:
    int variables = 1;
    std::vector<Clause> clauses{{1}};
    MissFormula(const Graph &g, Id root) : graph(g) {
        int target = miss(root,{});
        clauses.push_back({target});
        inlineSingleClauses();
    }

    // Decode a satisfying model to finite prefixes; all remaining digits are 0.
    std::map<Prime,std::vector<Prime>> witness(const CheckedSat &solver) const {
        std::map<Prime,std::vector<Prime>> words;
        for (const auto &[key, digits] : exits) {
            auto [p,j] = key;
            size_t length = 0;
            while (true) {
                auto it = thresholds.find({p,j,length});
                if (it == thresholds.end() || !solver.selected(it->second)) break;
                ++length;
            }
            auto d = std::find_if(digits.begin(),digits.end(),[&](int v){return solver.selected(v);});
            if (d == digits.end()) throw std::logic_error("missing exit symbol");
            auto &word = words[p];
            word.insert(word.end(),length,p-1);
            word.push_back(static_cast<Prime>(d-digits.begin()));
        }
        return words;
    }
};

// Independent direct reading of an ultimately-zero point for negative results.
bool contains(const Graph &g, Id id, const std::map<Prime,std::vector<Prime>> &words,
              std::map<Prime,size_t> depth) {
    if (id < 2) return id == 1;
    const auto &n = g.nodes[id];
    if (n.form == Form::Sum) {
        return std::any_of(n.children.begin(),n.children.end(),
            [&](Id c){return contains(g,c,words,depth);});
    }
    const auto &word = words.at(n.prime);
    size_t &k = depth[n.prime];
    Prime d;
    do { d = k < word.size() ? word[k] : 0; ++k; }
    while (n.form == Form::Arrow && d == n.prime-1);
    return contains(g,n.children.at(d),words,std::move(depth));
}

bool verify(const std::string &source, bool report) {
    if (!recursive_script::read(source,false).complete())
        throw std::runtime_error("unresolved assume");
    cf::Document document(source);
    auto term = document.parse();
    explicit_branches::requireExplicit(term);
    Graph graph;
    Id root = graph.build(term);
    MissFormula formula(graph,root);
    CheckedSat solver(formula.variables,formula.clauses);
    bool full = !solver.satisfiable();
    if (report)
        std::cout << "blocks=" << document.coverLabels().size()
                  << " variables=" << formula.variables << " clauses=" << formula.clauses.size()
                  << " checked_RUP_lemmas=" << solver.checked_lemmas << '\n';
    if (!full) {
        auto words = formula.witness(solver);
        if (contains(graph,root,words,{})) throw std::logic_error("counterexample replay failed");
        if (report) {
            std::cout << "UNCOVERED_POINT (zero tails)\n";
            for (const auto &[p,word] : words) {
                std::cout << "  " << p << " =";
                for (Prime d : word) std::cout << ' ' << d;
                std::cout << '\n';
            }
        }
        return false;
    }
    if (report) {
        auto support = cf::packedCones(term);
        auto distinct = cf::distinctPacked(support);
        std::cout << "FULL_ON_FINITE_EXITS\nminimum=" << cf::minimumPacked(term)
                  << " depth_families=" << support.rows()
                  << " moduli_distinct=" << (distinct.ok ? "yes" : "no");
        Prime fresh = 2;
        while (!isPrime(fresh) || support.axis_id.contains(fresh)) ++fresh;
        std::cout << " fresh_prime=" << fresh << '\n';
        if (!distinct.ok) return false;
    }
    return true;
}

void selfTest() {
    const std::vector<std::pair<std::string,bool>> cases{
        {"0",false}, {"1",true}, {"2(1,0)",false}, {"2(1,0)+2(0,1)",true},
        {"3↑(1,1)",true}, {"3↑(1,0)",false},
        {"3(1,1,0)+3↑(0,1)",false}, // hole needs a 2 followed by a 0
        {"3(1,1,0)+3_{2}3↑(1,1)",true},
        {"3↑(3_{0},3_{1})",false}, // the exit digit is consumed
        {"2(1,1)2_{0}+2_{1}",false}, // the first split still consumes a digit
        {"2↑(3_{1})+3(1,0,1)",true},
        {"3_{22}3↑(1,1)+3(1,1,3(1,1,0))",true}
    };
    for (const auto &[expr,expected] : cases)
        if (verify("cover = "+expr+";",false) != expected)
            throw std::logic_error("failed control: "+expr);
    std::cout << "controls=" << cases.size() << '/' << cases.size() << '\n';
}
} // namespace fixed_cover

int main(int argc, char **argv) {
    try {
        if (argc == 2 && std::string(argv[1]) == "--self-test") {
            fixed_cover::selfTest();
            return 0;
        }
        if (argc != 2) throw std::runtime_error("usage: verify_fixed_cover FILE.nrec | --self-test");
#ifdef _WIN32
        int count = 0;
        wchar_t **wide = CommandLineToArgvW(GetCommandLineW(),&count);
        if (!wide || count != 2) throw std::runtime_error("invalid file argument");
        std::filesystem::path path(wide[1]);
        LocalFree(wide);
#else
        std::filesystem::path path(argv[1]);
#endif
        std::ifstream file(path,std::ios::binary);
        if (!file) throw std::runtime_error("cannot open input");
        std::string source{std::istreambuf_iterator<char>(file),{}};
        return fixed_cover::verify(source,true) ? 0 : 1;
    } catch (const std::exception &e) {
        std::cerr << "ERROR: " << e.what() << '\n';
        return 2;
    }
}
