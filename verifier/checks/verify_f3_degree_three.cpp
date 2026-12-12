// Section 6. Check the actual finite list, without assuming any grouping by stage.
#include "../src/prefix_mdd.hpp"

int main(int argc, char **argv) {
    if (argc != 2) {
        std::cerr << "Usage: verify_f3_degree_three FILE.box\n";
        return 2;
    }
    std::ifstream input(argv[1]);
    if (!input) return 2;
    std::ostringstream text;
    text << input.rdbuf();
    const auto cover = finite_box::parse(text.str());
    const auto &axes = cover.space.axis;
    const std::vector<size_t> degree{1,1,1, 2,2,2, 3,3,3,3,3,3,3,3};
    if (axes.size() != degree.size() || cover.box.size() != 7030) return 1;
    for (size_t i = 0; i < axes.size(); ++i)
        if (axes[i].arity != (degree[i] == 1 ? 3 : degree[i] == 2 ? 9 : 27)) return 1;

    std::set<std::vector<size_t>> moduli;
    std::map<size_t, size_t> counts;
    auto weight = [&](const std::vector<size_t> &depth) {
        return std::inner_product(depth.begin(), depth.end(), degree.begin(), size_t{0});
    };
    const auto schema = prefix_mdd::schema(cover);
    for (const auto &box : cover.box) {
        auto depth = finite_box::depthVector(box, axes.size());
        if (!moduli.insert(depth).second) {
            std::cerr << "Repeated modulus\n";
            return 1;
        }
        ++counts[weight(depth)];
    }
    if (counts.begin()->first != 3 || counts.rbegin()->first != 22 ||
        counts.at(3) != 27 || weight(schema.max_depth) != 60) return 1;
    std::cout << moduli.size() << " distinct moduli, degrees 3..22, 27 cubics, LCM degree 60\n";

    // Terminal 1 represents the entire product, including all untested suffixes.
    prefix_mdd::Manager manager(schema);
    prefix_mdd::NodeId root = 0;
    for (const auto &box : cover.box)
        root = manager.unite(root, manager.compile(box));
    std::cout << "MDD root " << root << (root == 1 ? " FULL\n" : " NOT_FULL\n");
    return root == 1 ? 0 : 1;
}
