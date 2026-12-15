#include "conditional.hpp"

#include <iostream>

int main(int argc, char** argv) {
    if (argc != 2) return 1;
    language::Sources docs(argv[1]);
    language::Logs model(language::Model(docs.train), language::Model(docs.letters));
    auto signs = reuse::Messages::printed();
    std::cout << "key\tcondition\tcombinations\tpermutations\thigher\tties\n";
    for (std::string name : {"z340", "z408"}) {
        auto key = signs.known(Solution(name));
        for (std::string condition : {"six", "frequency", "shared", "both", "all"}) {
            conditional::Space space(signs, key, condition);
            std::array<conditional::Tally, 26> counts{};
            #pragma omp parallel for schedule(dynamic, 1)
            for (int i = 0; i < 26; ++i) {
                factors::Solver solver;
                auto rank = [&](std::string const& s) {
                    auto p = solver.solve(s, model);
                    return *std::max_element(p.begin(), p.end());
                };
                counts[i] = space.count(signs.x, rank, i);
            }
            conditional::Tally total;
            for (auto const& row : counts) total.join(row);
            std::cout << name << '\t' << condition << '\t' << total.combinations << '\t'
                      << total.assignments << '\t' << total.higher << '\t' << total.ties << '\n' << std::flush;
        }
    }
}
