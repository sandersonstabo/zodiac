#include "passages.hpp"

#include <iostream>

namespace {
struct Report {
    passages::Profile audit;
    std::vector<passages::Hit> hits;
};
}

int main(int argc, char** argv) {
    if (argc != 3 && argc != 4) return 1;
    bool words = argc == 4 && std::string_view(argv[3]) == "--words";
    if (argc == 4 && !words) return 1;
    auto texts = passages::load(argv[1]);
    auto methods = routes::family();
    auto x = read_pattern("z13").symbols, y = read_pattern("z32").symbols;
    std::vector<Report> reports(methods.size());
    #pragma omp parallel for schedule(dynamic, 1)
    for (size_t i = 0; i < methods.size(); ++i) {
        auto const& route = methods[i];
        auto small = passages::scan(texts, in_order(x, route.short_side), words);
        auto large = passages::scan(texts, in_order(y, route.long_side), words);
        auto& report = reports[i];
        report.hits = passages::link(small, large);
        if (i == 0) {
            report.audit = std::move(small.profile);
            report.audit.merge(large.profile);
        }
    }
    std::ofstream audit(argv[2]);
    if (!audit) throw std::runtime_error("Cannot open audit output");
    audit << "source\tlength\twhole\texact\tone\ttwo\tmore\n";
    for (auto const& [key, counts] : reports[0].audit) {
        auto [id, size, whole] = key;
        if (words && !whole) continue;
        audit << texts.at(id).name << '\t' << size << '\t' << whole;
        for (auto c : counts) audit << '\t' << c;
        audit << '\n';
    }
    audit.close();
    if (!audit) throw std::runtime_error("Cannot finish audit output");
    std::cout << "route\tshort_source\tstart\tlength\twhole\tlong_source\tstart\tlength\twhole\tlocal\ttotal\n";
    auto print = [&](passages::Span const& span) {
        std::cout << '\t' << texts.at(span.document).name << '\t' << span.start + 1 << '\t' << span.size << '\t' << span.whole;
    };
    for (size_t i = 0; i < methods.size(); ++i) {
        for (auto const& hit : reports[i].hits) {
            std::cout << methods[i].name;
            print(hit.left);
            print(hit.right);
            std::cout << '\t' << hit.local << '\t' << hit.total << '\n';
        }
    }
}
