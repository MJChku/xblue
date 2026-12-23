// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
// Score a saved, checker-legal submission. File edges can be undirected and in
// any order. Root each tree before passing it to the library's delay model.
#include "routing/core/json.hpp"
#include "routing/core/tree.hpp"

using namespace routing;

int main(int argc, char** argv) {
    if (argc != 3) return 1;
    std::ifstream caseFile(argv[1]), layoutFile(argv[2]);
    if (!caseFile || !layoutFile) return 1;
    const Case instance = readCase(caseFile);
    std::stringstream buffer;
    buffer << layoutFile.rdbuf();
    const std::string text = buffer.str();
    const J layout = P{text.c_str()}.v();
    auto vertex = [&](const J& v) {
        return int(v.a.at(0).n + instance.width*v.a.at(1).n + instance.planeSize*v.a.at(2).n);
    };
    std::vector<int> depth(instance.vertexCount), seen(instance.vertexCount, -1);
    for (const auto& route : layout["routes"].a) {
        const int net = route["net"].n;
        std::unordered_map<int, std::vector<int>> neighbors;
        for (const auto& edge : route["edges"].a) {
            const int a = vertex(edge.a.at(0)), b = vertex(edge.a.at(1));
            neighbors[a].push_back(b);
            neighbors[b].push_back(a);
        }
        const int root = instance.nets.at(net).root;
        Edges tree{{root, -1}};
        seen.at(root) = net;
        for (size_t i=0; i<tree.size(); ++i) {
            const auto [from, parent] = tree[i];
            for (int to : neighbors[from]) {
                if (to == parent) continue;
                if (seen.at(to) == net) return 2;
                seen[to] = net;
                tree.emplace_back(to, from);
            }
        }
        if (tree.size() != route["edges"].a.size()+1) return 2;
        std::cout << net << ' ' << treeDelay(instance, net, tree, depth) << '\n';
    }
}
