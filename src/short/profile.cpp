#include "thresholds.hpp"
#include "solver.hpp"
#include "../spacing/vocabulary.hpp"
#include <iostream>

namespace shortwords {
inline constexpr unsigned activeStart = 9, circleStart = activeStart+16, count = circleStart+26;
using Profile = std::array<Group,count>;

void observe(Solver* engine, Values const& v, Domain const& d, unsigned cost, unsigned active, Profile& results) {
    std::array<unsigned,3> ids{cost,activeStart+active,circleStart+v[2]};
    for (auto id : ids) {
        ++results[id].rows;
        results[id].volume += volume(d);
    }
    if (!engine) return;
    auto mask = expand(v,d);
    engine->fill(d);
    for (unsigned b = 0; b < 2; ++b) {
        auto const& sheet = engine->run(d,b);
        for (auto id : ids) results[id].modes[b].add(sheet,mask);
    }
}

void print(Profile const& results, Corpus const* corpus) {
    std::unique_ptr<boxes::Store> bank;
    if (corpus) bank = std::make_unique<boxes::Store>(*corpus);
    std::cout << "test\tvalue\tsets\treadings";
    if (bank) std::cout << "\tboundary\tmodel\treading\tsegments\tchosen\ttotal";
    std::cout << '\n';
    for (unsigned i = 0; i < count; ++i) {
        auto const& group = results[i];
        auto columns = [&] {
            if (i<activeStart) std::cout << "changes\t" << i;
            else if (i<circleStart) std::cout << "unit_signs\t" << (i==activeStart ? "-" : subset(std::string(repeated),i-activeStart));
            else std::cout << "circle\t" << char('A'+i-circleStart);
            std::cout << '\t' << group.rows << '\t' << group.volume;
        };
        if (!bank) {
            columns();
            std::cout << '\n';
            continue;
        }
        for (unsigned b = 0; b < 2; ++b) for (bool change : {false,true}) {
            auto const& x = group.modes[b];
            auto const& best = x.best(change);
            boxes::Shape shape{13,bool(b),{}};
            auto result = bank->run(shape,best.row);
            auto const& path = result.best(325,change);
            auto mass = bank->run(shape,boxes::exact(path.display)).mass;
            Number chosen = change ? mass.score(325) : mass.literal;
            Number total = change ? x.mass.score(325) : x.mass.literal;
            if (path.count!=best.score || total<chosen || !best.score) throw std::logic_error("Incorrect profile");
            columns();
            std::cout << '\t' << (b ? "whole" : "clipped") << '\t' << (change ? "spelling" : "literal")
                << '\t' << path.display << '\t' << path.words << '\t' << chosen << '\t' << total << '\n';
        }
    }
}
}

int main(int argc, char** argv) {
    using namespace shortwords;
    if (argc > 4) return 1;
    Thresholds thresholds(units::actual());
    auto sizes = thresholds.build();
    for (auto n : sizes) std::cerr << n << ' ';
    std::cerr << "rules\n";
    Region source("common",thresholds.layout.x,thresholds.layout.y);
    auto outside = thresholds.converter.masks.back();
    std::unique_ptr<Corpus> corpus;
    std::unique_ptr<Lexicon> dictionary;
    if (argc>1) {
        corpus = std::make_unique<Corpus>(spacing::data(argc,argv),std::vector<size_t>{13});
        dictionary = std::make_unique<Lexicon>(*corpus);
    }
    Profile result;
    #pragma omp parallel
    {
        Profile local;
        std::unique_ptr<Solver> solver;
        if (corpus) solver = std::make_unique<Solver>(*dictionary,corpus->tokens);
        #pragma omp for schedule(dynamic,64)
        for (unsigned i = 0; i < sequenceCount; ++i) {
            auto v = letters(i);
            if (solver) solver->start(v);
            unsigned active = 0;
            for (unsigned s = 0; s < 4; ++s)
                if (!(outside&(1u<<v[s]))) active |= 1u<<s;
            source.each(v,[&](Domain const& d) {
                thresholds.each(v,d,[&](Domain const& region, unsigned cost) {
                    observe(solver.get(),v,region,cost,active,local);
                });
            });
        }
        #pragma omp critical
        for (unsigned j = 0; j < count; ++j) result[j].combine(local[j]);
    }
    print(result,corpus.get());
}
