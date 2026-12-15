#include "keyphrase.hpp"

#include <iostream>
#include <iomanip>

int main(int argc, char** argv) {
    if (argc != 3) return 1;
    std::string reference = argv[2];
    auto x = read_pattern("z13").symbols;
    auto y = read_pattern("z32").symbols;
    auto alphabet = phrase::strip(y);
    auto sites = history::placements(y);
    std::map<std::string,std::string> phrases{
        {"english","AWORDTOTHEWISEISSUFFICIENT"},
        {"latin","SUAVITERINMODOFORTITERINRE"},
        {"plain","ABCDEFGHIJKLMNOPQRSTUVWXYZ"}
    };
    std::vector<std::vector<phrase::Fit>> readings;
    auto sets = history::short_sets(argv[1]);
    for (auto const& guess : sets.at("combined")) readings.push_back(phrase::options(x,guess));
    std::cout << std::setprecision(14) << "sample\tspan\tkey\tlabels\tfixed\tdensity\ttotal\tpeak_share\tbest\tn0\tn1\tn2\tn3\n";
    auto m = linkage::model(argv[1],reference,5);
    for (int span : {2,3,5}) {
        m.degree = span;
        for (auto const& [label, phrase] : phrases) {
            std::map<std::string,size_t> index;
            std::vector<std::string> targets, mapped;
            for (auto const& ids : sites) {
                auto order = "[z" + ids.substr(0,3);
                auto v = phrase::transfer(alphabet,phrase,order);
                mapped.push_back(v);
                if (index.try_emplace(v,index.size()).second) targets.push_back(v);
            }
            std::vector<phrase::Evaluation> values(targets.size());
            std::vector<history::Counts> counts(targets.size());
            #pragma omp parallel for schedule(dynamic)
            for (size_t i = 0; i < targets.size(); ++i) {
                auto const& v = targets[i];
                values[i] = phrase::evaluate(x,v,m);
                for (auto const& options : readings) {
                    int cost = 4;
                    for (auto const& option : options) cost = std::min(cost,option.compare(v));
                    if (cost < 4) ++counts[i][cost];
                }
            }
            for (size_t i = 0; i < sites.size(); ++i) {
                auto j = index.at(mapped[i]);
                auto const& r = values[j];
                std::cout << reference << '\t' << span << '\t' << label << "\t[z" << sites[i].substr(0,3)
                          << '\t' << mapped[i] << '\t' << r.density << '\t' << r.total << '\t'
                          << r.peak/r.total << '\t' << r.best;
                for (auto n : counts[j]) std::cout << '\t' << n;
                std::cout << '\n';
            }
        }
    }
}
