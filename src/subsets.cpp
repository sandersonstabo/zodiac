#include "keyphrase.hpp"
#include "linkage/order.hpp"
#include "linkage/subsets.hpp"

#include <iomanip>
#include <iostream>

int main(int argc, char** argv) {
    if (argc < 5) return 1;
    auto x = read_pattern("z13").symbols;
    auto y = read_pattern("z32").symbols;
    int span = std::stoi(argv[3]);
    auto m = linkage::model(argv[1],argv[2],span);
    auto q = linkage::short_side(x,m);
    q.normalize();
    auto enabled = history::placements(y);
    std::cout << std::setprecision(14) << "sample\tspan\tplacement\tmode\tmembers\tweight\tbits\tcompletion\tshare\n";
    for (int arg = 4; arg < argc; ++arg) {
        std::string triple = argv[arg];
        if (std::ranges::find(enabled,triple+"[z") == enabled.end()) return 1;
        auto axes = "[z"+triple;
        auto r = linkage::Strategy(y,axes,m).compute(y,axes,m);
        r.normalize();
        r.axes = linkage::signature;
        linkage::Decomposition sums(q,r,m);
        auto prefix = std::string(argv[2])+"\t"+argv[3]+"\t"+triple+"\t";
        for (auto const& s : sums.parts)
            std::cout << prefix << "subset\t" << (s.axes.empty() ? "-" : s.axes)
                      << '\t' << s.weight << '\t' << s.bits << "\t-\t-\n";
        for (int i = 0; i < 5; ++i)
            std::cout << prefix << "share\t" << linkage::signature[i] << "\t-\t" << sums.share(i) << "\t-\t-\n";
        for (auto const& p : linkage::peaks(q,r,m,32)) {
            auto text = linkage::decode(p.index,m.base,5);
            auto best = phrase::evaluate(x,text,m);
            std::cout << prefix << "peak\t" << text << '\t' << p.weight << "\t-\t"
                      << best.best << '\t' << best.peak/best.total << '\n';
        }
        std::cout.flush();
    }
}
