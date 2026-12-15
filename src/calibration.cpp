#include "linkage/calibration.hpp"

#include <iostream>
#include <iomanip>

namespace {

using namespace linkage;
constexpr int pilot = 16;

void plan(std::vector<Scenario> const& jobs, Model const& m) {
    std::vector<std::string> records(jobs.size());
    #pragma omp parallel for schedule(dynamic)
    for (size_t i = 0; i < jobs.size(); ++i) {
        auto const& t = jobs[i];
        auto x = Strategy(t.x,signature,m);
        for (int j = 0; j < (i == 0 ? 1 : 2); ++j) {
            auto const& y = j ? t.other : t.y;
            auto sets = batches(y,1300321970+2*i+j);
            uint64_t first = 0, sample = 0, all = 0;
            int sliced = 0;
            for (size_t k = 0; k < sets.size(); ++k) {
                Strategy s(y,sets[k],m);
                if (!k) first = s.order.work;
                if (k <= pilot) sample += s.order.work;
                all += s.order.work;
                sliced += bool(s.sliced);
            }
            records[i] += std::to_string(i) + "\t" + std::to_string(j) + "\t" +
                std::to_string(x.order.work) + "\t" + std::to_string(first) + "\t" +
                std::to_string(sample) + "\t" + std::to_string(all) + "\t" + std::to_string(sliced) + "\n";
        }
    }
    std::cout << "id\tindependent\tx\ttrue\tpilot\tall\tsliced\n";
    for (auto const& row : records) std::cout << row;
}

void compare(Scenario const& t, size_t i, bool independent, Model const& m, Alignments const& views,
             int cutoff, std::string const& source) {
    auto const& y = independent ? t.other : t.y;
    auto sets = batches(y,1300321970+2*i+independent);
    Comparison evidence;
    for (auto const& labels : sets) {
        Strategy s(y,labels,m);
        auto table = s.compute(y,labels,m);
        auto norm = table.normalize();
        evidence.observe(views.evaluate(table),pilot,norm,s.order.work);
        if (evidence.resolved(pilot,cutoff,sets.size())) break;
    }
    auto const& full = evidence.full;
    auto const& broad = evidence.diverse;
    bool done = size_t(full.groups) == sets.size();
    std::cout << source << '\t' << m.degree << '\t' << i << '\t' << t.code << '\t' << t.index << '\t'
              << (i == 0 ? "actual" : independent ? "independent" : "linked") << '\t'
              << full.groups << '\t' << evidence.work << '\t' << evidence.minimum_norm << '\t'
              << evidence.maximum_norm << '\t' << full.truth << '\t' << full.closest << '\t'
              << 1+full.same_sites << '\t' << 1+full.rivals << '\t' << done << '\t'
              << full.estimate(sets.size()) << '\t' << full.error(sets.size()) << '\t'
              << broad.truth << '\t' << 1+broad.rivals << '\t' << broad.estimate(sets.size()) << '\t'
              << broad.error(sets.size()) << '\n' << std::flush;
}

}

int main(int argc, char** argv) {
    if (argc != 7 && argc != 3) return 1;
    auto jobs = linkage::trials();
    if (argc == 3) {
        if (std::string(argv[1]) != "--plan") return 1;
        plan(jobs,linkage::Model(26,std::stoi(argv[2])));
        return 0;
    }
    auto sample = std::string(argv[2]);
    int degree = std::stoi(argv[3]);
    auto first = std::stoul(argv[4]), last = std::stoul(argv[5]);
    int cutoff = std::stoi(argv[6]);
    if (first > last || last >= jobs.size() || cutoff < 1 || degree < 1 || degree > 3) return 1;
    auto m = linkage::model(argv[1],sample,degree);
    std::cout << std::setprecision(14)
              << "sample\tspan\tid\tsource\tindex\tmode\tsets\twork\tnorm_min\tnorm_max\ttrue\tnearest\twithin\trank_low\tcomplete\testimate\tse\tvaried\tvaried_low\tvaried_estimate\tvaried_se\n";
    for (auto i = first; i <= last; ++i) {
        auto const& t = jobs[i];
        auto a = Strategy(t.x,signature,m).compute(t.x,std::string(signature),m);
        a.normalize();
        density(a,m);
        Alignments views(a,m.base);
        compare(t,i,false,m,views,cutoff,sample);
        if (i) compare(t,i,true,m,views,cutoff,sample);
    }
}
