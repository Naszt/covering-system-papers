// Compare the expanded ordered trees, including every annotation on a covered input.
#include "construction_frontend.hpp"
#include <fstream>
#include <iostream>
#include <iterator>
#include <set>
#include <tuple>

using construction_frontend::Document;
using construction_frontend::Ptr;
using construction_frontend::Term;

std::string readFile(const char* path) {
    std::ifstream file(path, std::ios::binary);
    if (!file) throw std::runtime_error("Cannot open " + std::string(path));
    return {std::istreambuf_iterator<char>(file), {}};
}

bool sameTree(const Ptr& a, const Ptr& b, std::set<std::pair<const Term*, const Term*>>& seen) {
    if (!seen.emplace(a.get(), b.get()).second) return true;
    auto fields = [](const Term& node) {
        return std::tie(node.kind, node.value, node.prime, node.power, node.fixed_placement,
                        node.bound_reference, node.exact_copy, node.reference);
    };
    if (fields(*a) != fields(*b) || a->child.size() != b->child.size()) return false;
    for (std::size_t i = 0; i < a->child.size(); ++i) {
        if (!sameTree(a->child[i], b->child[i], seen)) return false;
    }
    return true;
}

int main(int argc, char** argv) {
    try {
        if (argc != 3) throw std::runtime_error("Usage: compare_recipe ORIGINAL READBACK");
        auto original = readFile(argv[1]);
        auto readback = readFile(argv[2]);
        Document source(original), paper(readback);
        auto definitions = recursive_script::read(original, false).definition;
        if (definitions.size() != recursive_script::read(readback, false).definition.size()
            || source.coverLabels() != paper.coverLabels())
            throw std::runtime_error("Definition count or ordered top-level labels differ");
        std::set<std::pair<const Term*, const Term*>> seen;
        for (const auto& entry : definitions) {
            if (!sameTree(source.named(entry.first), paper.named(entry.first), seen))
                throw std::runtime_error("Different definition: " + entry.first);
        }
        if (!sameTree(source.parse(), paper.parse(), seen))
            throw std::runtime_error("Different root");
        std::cout << definitions.size() << " definitions, " << source.coverLabels().size()
                  << " ordered root blocks matched\n";
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
