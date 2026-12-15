#include "linkage/sampling.hpp"

#include <iomanip>
#include <iostream>

namespace {

using namespace linkage;

uint64_t seed(size_t task, int batch, uint64_t initial) {
    Random gen(initial + task*65537 + batch);
    return gen();
}

void evaluate(Scenario const& trial, size_t id, Prior const& x, Model const& m, std::string const& source,
              std::string const& mode, int batches, size_t draws, uint64_t initial, Mixture mix) {
    Sites sites(mode == "independent" ? trial.other : trial.y);
    size_t k = sites.assignments.size();
    auto direct = sites.direct;
    std::vector<Accumulator> blocks(batches,Accumulator(k));
    #pragma omp parallel for schedule(static)
    for (int i = 0; i < batches; ++i) {
        auto batch_seed = seed(2*id+(mode=="independent"),i,initial);
        blocks[i] = linkage::sample(x,m,sites,mix,batch_seed,draws);
    }
    Accumulator total(k);
    auto line = [&](Accumulator const& r, int b, size_t j) {
        auto rank = [&](auto const& values) {
            return std::count_if(values.begin(),values.end(),[&](double d){return d >= values[j];});
        };
        std::cout << source << '\t' << m.degree << '\t' << id << '\t' << trial.code << '\t' << trial.index
                  << '\t' << mode << '\t' << b << '\t' << sites.labels(j) << '\t' << r.count << '\t'
                  << r.sum/r.count << '\t' << r.sum*r.sum/r.squared << '\t' << r.peak/r.sum << '\t'
                  << r.weighted[j]/r.sum << '\t' << rank(r.weighted) << '\t' << r.varied[j]/r.sum << '\t'
                  << rank(r.varied) << '\t' << r.diagonal[j]/r.sum << '\t'
                  << sites.labels(std::ranges::max_element(r.weighted)-r.weighted.begin()) << '\t'
                  << sites.labels(std::ranges::max_element(r.varied)-r.varied.begin()) << '\n';
    };
    for (int b = 0; b < batches; ++b) {
        total.append(blocks[b]);
        line(blocks[b],b,direct);
    }
    if (mode == "actual") {
        for (size_t j = 0; j < k; ++j) line(total,-1,j);
    } else line(total,-1,direct);
    std::cout.flush();
}

}

int main(int argc, char** argv) {
    if (argc < 9 || argc > 10) return 1;
    auto cases = linkage::trials();
    std::string source = argv[2];
    int degree = std::stoi(argv[3]);
    size_t first = std::stoul(argv[4]), last = std::stoul(argv[5]);
    int batches = std::stoi(argv[6]);
    size_t draws = std::stoull(argv[7]);
    auto initial = std::stoull(argv[8]);
    Mixture mix = argc == 10 ? unguided : guided;
    if (argc == 10 && std::string(argv[9]) != "--plain") return 1;
    if (first > last || last >= cases.size() || batches < 1 || batches > 4096 || !draws) return 1;
    auto m = linkage::model(argv[1],source,degree);
    std::cout << std::setprecision(14)
              << "sample\tspan\tid\tsource\tindex\tmode\tbatch\tlabels\tdraws\tnorm\tess\tlargest\tratio\trank\tvaried\tvaried_rank\tdiagonal\tbest\tvaried_best\n";
    for (size_t i = first; i <= last; ++i) {
        auto const& trial = cases[i];
        auto plan = Strategy(trial.x,signature,m);
        auto table = plan.compute(trial.x,std::string(signature),m);
        buffers() = Bins{};
        double norm = table.normalize();
        std::cerr << i << '\t' << plan.order.width << '\t' << plan.order.work << '\t' << norm << '\n';
        Prior distribution(std::move(table),m);
        auto run = [&](std::string const& mode) {
            evaluate(trial,i,distribution,m,source,mode,batches,draws,initial,mix);
        };
        if (i == 0) run("actual");
        else {
            run("linked");
            run("independent");
        }
    }
}
