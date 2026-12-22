#pragma once
#include <algorithm>
#include <cmath>
#include <cstdlib>
#include <stdexcept>
#include <vector>

namespace fixed_cover {
using Clause = std::vector<int>;

// A conflict search supplies hints. Each new clause, including the final empty
// clause, is checked by unit propagation from the negation of that clause.
class CheckedSat {
    int variables;
    std::vector<Clause> clauses;
    std::vector<std::vector<int>> watches;
    std::vector<signed char> value, phase;
    std::vector<int> level, reason, trail, boundaries;
    std::vector<double> activity;
    double increment = 1;
    size_t head = 0;
    int initial_conflict = -1;

    int truth(int literal) const {
        return literal > 0 ? value[literal] : -value[-literal];
    }
    bool assign(int literal, int cause) {
        if (truth(literal)) return truth(literal) > 0;
        int v = std::abs(literal);
        value[v] = phase[v] = literal > 0 ? 1 : -1;
        level[v] = static_cast<int>(boundaries.size());
        reason[v] = cause;
        trail.push_back(literal);
        return true;
    }
    int add(Clause clause) {
        int id = static_cast<int>(clauses.size());
        clauses.push_back(std::move(clause));
        const auto &c = clauses.back();
        if (c.size() >= 2) {
            watches[variables + c[0]].push_back(id);
            watches[variables + c[1]].push_back(id);
        }
        return id;
    }
    int propagate() {
        while (head < trail.size()) {
            int dead = -trail[head++];
            auto &list = watches[variables + dead];
            for (size_t i = 0; i < list.size();) {
                int id = list[i];
                Clause &c = clauses[id];
                if (c[0] == dead) std::swap(c[0], c[1]);
                if (c[1] != dead) throw std::logic_error("invalid watch");
                if (truth(c[0]) > 0) { ++i; continue; }
                size_t k = 2;
                while (k < c.size() && truth(c[k]) < 0) ++k;
                if (k < c.size()) {
                    std::swap(c[1], c[k]);
                    watches[variables + c[1]].push_back(id);
                    list[i] = list.back();
                    list.pop_back();
                } else {
                    if (!assign(c[0], id)) return id;
                    ++i;
                }
            }
        }
        return -1;
    }
    Clause analyze(int conflict) {
        Clause result{0};
        std::vector<bool> seen(variables + 1);
        size_t at = trail.size();
        int pivot = 0, pending = 0, source = conflict;
        do {
            if (source < 0) throw std::logic_error("missing conflict reason");
            for (int literal : clauses[source]) {
                int v = std::abs(literal);
                if (v == std::abs(pivot) || seen[v] || level[v] == 0) continue;
                seen[v] = true;
                activity[v] += increment;
                if (level[v] == static_cast<int>(boundaries.size())) ++pending;
                else result.push_back(literal);
            }
            do { pivot = trail.at(--at); } while (!seen[std::abs(pivot)]);
            source = reason[std::abs(pivot)];
        } while (--pending);
        result[0] = -pivot;
        if (result.size() > 1) {
            auto highest = std::max_element(result.begin()+1, result.end(),
                [&](int a, int b){return level[std::abs(a)] < level[std::abs(b)];});
            std::iter_swap(result.begin()+1, highest);
        }
        return result;
    }
    void backtrack(size_t target) {
        if (boundaries.size() <= target) return;
        size_t keep = boundaries[target];
        while (trail.size() > keep) {
            value[std::abs(trail.back())] = 0;
            trail.pop_back();
        }
        head = std::min(head, keep);
        boundaries.resize(target);
    }

    // This check has a separate assignment and does not trust decision levels,
    // watched literals, or the search's claimed implications. Only clause IDs
    // and their trial order are taken from the search.
    void verifyLemma(const Clause &lemma, int conflict) {
        std::vector<signed char> fresh(variables + 1);
        auto sign = [&](int x){return x > 0 ? fresh[x] : -fresh[-x];};
        for (int x : lemma) fresh[std::abs(x)] = x > 0 ? -1 : 1;
        auto inspect = [&](int id) {
            int unit = 0;
            for (int x : clauses.at(id)) {
                int s = sign(x);
                if (s > 0 || (s == 0 && unit)) return false;
                if (s == 0) unit = x;
            }
            if (!unit) return true;
            fresh[std::abs(unit)] = unit > 0 ? 1 : -1;
            return false;
        };
        for (int literal : trail) {
            int id = reason[std::abs(literal)];
            if (id >= 0 && inspect(id)) { ++checked_lemmas; return; }
        }
        if (!inspect(conflict)) throw std::logic_error("unit proof failed");
        ++checked_lemmas;
    }
public:
    size_t checked_lemmas = 0;
    CheckedSat(int count, const std::vector<Clause> &input)
        : variables(count), watches(2*count+1), value(count+1),
          phase(count+1,-1), level(count+1), reason(count+1,-1), activity(count+1) {
        for (auto c : input) {
            for (int x : c)
                if (!x || std::abs(x) > count) throw std::logic_error("invalid literal");
            std::sort(c.begin(), c.end());
            c.erase(std::unique(c.begin(), c.end()), c.end());
            if (std::any_of(c.begin(), c.end(), [&](int x){
                    return std::binary_search(c.begin(), c.end(), -x);
                })) continue;
            for (int x : c) activity[std::abs(x)] += 1.0/c.size();
            int id = add(std::move(c));
            const auto &row = clauses[id];
            if (row.empty() || (row.size() == 1 && !assign(row[0], id)))
                initial_conflict = id;
        }
    }
    bool satisfiable() {
        int conflict = initial_conflict;
        size_t restart = 200;
        while (true) {
            if (conflict < 0) conflict = propagate();
            if (conflict >= 0) {
                if (boundaries.empty()) { verifyLemma({}, conflict); return false; }
                Clause lemma = analyze(conflict);
                verifyLemma(lemma, conflict);
                size_t target = lemma.size() == 1 ? 0 : level[std::abs(lemma[1])];
                backtrack(target);
                int id = add(std::move(lemma));
                if (!assign(clauses[id][0], id)) throw std::logic_error("invalid backjump");
                increment *= 1.05;
                if (increment > 1e90) {
                    for (double &score : activity) score *= 1e-90;
                    increment *= 1e-90;
                }
                conflict = -1;
            } else {
                if (checked_lemmas >= restart) {
                    backtrack(0);
                    restart = checked_lemmas + 200;
                    continue;
                }
                int best = 0;
                for (int i = 1; i <= variables; ++i)
                    if (!value[i] && (!best || activity[i] > activity[best])) best = i;
                if (!best) {
                    for (const Clause &c : clauses)
                        if (std::none_of(c.begin(), c.end(), [&](int x){return truth(x) > 0;}))
                            throw std::logic_error("invalid satisfying assignment");
                    return true;
                }
                boundaries.push_back(static_cast<int>(trail.size()));
                assign(phase[best] > 0 ? best : -best, -1);
            }
        }
    }
    bool selected(int literal) const { return truth(literal) > 0; }
};
} // namespace fixed_cover
