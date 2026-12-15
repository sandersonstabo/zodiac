#include "linkage/evidence.hpp"
#include "pattern.hpp"

#include <iomanip>
#include <iostream>

int main(int argc, char** argv) {
    if (argc != 4) return 1;
    int span = std::stoi(argv[3]);
    if (span < 1 || span > 3) return 1;
    auto model = linkage::model(argv[1], argv[2], span);
    auto a = linkage::short_side(read_pattern("z13").symbols, model);
    auto b = linkage::long_side(read_pattern("z32").symbols, model);
    std::cout << std::setprecision(14) << "sample\tspan\tmode\tsigns\tweight\n";
    auto line = [&](std::string_view label, std::string_view signs, double value) {
        std::cout << argv[2] << '\t' << span << '\t' << label << '\t' << signs << '\t' << value << '\n';
    };
    line("total", "short", a.normalize());
    line("total", "long", b.normalize());
    line("match", linkage::signature, linkage::ratio(a, b, model));
    for (auto c : linkage::signature) {
        auto x = linkage::marginal(a, c, model.base), y = linkage::marginal(b, c, model.base);
        line("drop", x.axes, linkage::ratio(x, y, model));
    }
    linkage::density(a, model);
    auto concentration = linkage::summarize(a, b, model.base);
    for (int k = 1; k <= 5; ++k) {
        line("diversity", std::to_string(k), concentration.weights[k]);
        line("peak", linkage::decode(concentration.index[k], model.base, 5), concentration.peak[k]);
    }
    auto mapping = linkage::permutations();
    auto scores = linkage::permute(a, b, model.base);
    for (size_t i = 0; i < scores.size(); ++i) line("shuffle", mapping[i], scores[i]);
}
