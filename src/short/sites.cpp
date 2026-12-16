#include "sites.hpp"
#include "solver.hpp"
#include "../spacing/vocabulary.hpp"
#include <iostream>

namespace shortwords {
using Distribution = std::map<std::pair<Sites,unsigned>,Group>;

struct EntryName {
    std::string edit, site, radians, inches, metric;
    std::string eSigns = "-";
    auto operator<=>(EntryName const&) const = default;
};

inline constexpr std::array names{"exact","replace","omit","insert","swap"};

using Summary = std::map<EntryName,Group>;

Summary summarize(std::vector<Variant> const& words, Distribution const& data) {
    Summary result;
    std::array<Sites,5> sets{};
    for (size_t i = 0; i < words.size(); ++i) sets[static_cast<size_t>(words[i].edit)] |= Sites{1}<<i;
    for (auto const& [key,group] : data) {
        auto [mask,signs] = key;
        result[{"all","-","-","-","base"}].combine(group);
        auto letter = signs ? subset(std::string(repeated),signs) : "-";
        result[{"profile",std::to_string(mask),"-","-","class",letter}].combine(group);
        bool strict = mask&1;
        for (size_t j = 0; j < sets.size(); ++j) {
            auto bits = mask&sets[j];
            auto n = std::popcount(bits);
            auto label = names[j];
            result[{label,std::to_string(n),"-","-","sites"}].combine(group);
            if (!n) continue;
            result[{label,"-","-","-","any"}].combine(group);
            if (!strict) {
                result[{label,"-","-","-","new"}].combine(group);
                result[{label,std::to_string(n),"-","-","new_sites"}].combine(group);
            }
            for (; bits; bits &= bits-1) {
                auto const& v = words[std::countr_zero(bits)];
                auto entry = [&](std::string key) -> Group& {
                    return result[{label,v.site,v.radians,v.inches,key}];
                };
                entry("any").combine(group);
                if (!strict) {
                    entry("new").combine(group);
                    if (n==1) entry("only").combine(group);
                }
            }
        }
    }
    return result;
}

void report(Summary const& rows, Corpus const* corpus) {
    std::unique_ptr<boxes::Store> bank;
    if (corpus) bank = std::make_unique<boxes::Store>(*corpus);
    std::cout << "operation\tsite\tradians\tinches\tmetric\te_signs\tsets\treadings";
    if (bank) std::cout << "\tboundary\tmodel\treading\tsegments\tpath\tchosen\ttotal";
    std::cout << '\n';
    for (auto const& [name,group] : rows) {
        auto start = [&] {
            std::cout << name.edit << '\t' << name.site << '\t' << name.radians << '\t' << name.inches
                << '\t' << name.metric << '\t' << name.eSigns << '\t' << group.rows << '\t' << group.volume;
        };
        if (!bank) {
            start();
            std::cout << '\n';
            continue;
        }
        for (unsigned b = 0; b < 2; ++b) for (bool change : {false,true}) {
            auto const& mode = group.modes[b];
            auto const& best = mode.best(change);
            Number total = change ? mode.mass.score(325) : mode.mass.literal;
            start();
            std::cout << '\t' << (b ? "whole" : "clipped") << '\t' << (change ? "spelling" : "literal");
            if (!best.score) {
                if (total!=0) throw std::logic_error("Missing winner");
                std::cout << "\t-\t-\t0\t0\t0\n";
                continue;
            }
            boxes::Shape shape{13,bool(b),{}};
            auto result = bank->run(shape,best.row);
            auto const& path = result.best(325,change);
            auto mass = bank->run(shape,boxes::exact(path.display)).mass;
            Number chosen = change ? mass.score(325) : mass.literal;
            if (path.count!=best.score || total<chosen) throw std::logic_error("Incorrect score");
            std::cout << '\t' << path.display << '\t' << path.words << '\t' << path.count << '\t' << chosen << '\t' << total << '\n';
        }
    }
}
}

int main(int argc, char** argv) {
    using namespace shortwords;
    if (argc > 4) return 1;
    SitesIndex index(units::actual());
    Region source("common",index.layout.x,index.layout.y);
    std::unique_ptr<Corpus> corpus;
    std::unique_ptr<Lexicon> dictionary;
    if (argc>1) {
        corpus = std::make_unique<Corpus>(spacing::data(argc,argv),std::vector<size_t>{13});
        dictionary = std::make_unique<Lexicon>(*corpus);
    }
    Distribution result;
    #pragma omp parallel
    {
        Distribution local;
        std::unique_ptr<Solver> solver;
        if (corpus) solver = std::make_unique<Solver>(*dictionary,corpus->tokens);
        #pragma omp for schedule(dynamic,64)
        for (unsigned i = 0; i < sequenceCount; ++i) {
            auto v = letters(i);
            unsigned signs = 0;
            for (unsigned q = 0; q < 4; ++q)
                if (v[q]=='E'-'A') signs |= 1u<<q;
            if (solver) solver->start(v);
            source.each(v,[&](Domain const& d) {
                index.each(v,d,[&](Domain const& region, Sites mask) {
                    auto& group = local[{mask,signs}];
                    ++group.rows;
                    group.volume += volume(region);
                    if (!solver) return;
                    solver->fill(region);
                    auto fixed = expand(v,region);
                    for (unsigned b = 0; b < 2; ++b)
                        group.modes[b].add(solver->run(region,b),fixed);
                });
            });
        }
        #pragma omp critical
        for (auto const& [id,group] : local) result[id].combine(group);
    }
    std::cerr << result.size() << " distinct signatures\n";
    report(summarize(index.words,result),corpus.get());
}
