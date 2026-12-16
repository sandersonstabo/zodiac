#include "solver.hpp"
#include "../spacing/vocabulary.hpp"
#include <iostream>
#ifdef _OPENMP
#include <omp.h>
#endif

namespace shortwords {
void output(boxes::Store& bank, Region const& region, Group const& group, uint64_t begin, uint64_t end) {
    if (!group.rows) return;
    for (unsigned b = 0; b < 2; ++b) {
        auto const& c = group.modes[b];
        boxes::Shape shape{13,bool(b),{}};
        for (bool edit : {false,true}) {
            auto const& best = c.best(edit);
            auto winner = bank.run(shape,best.row);
            auto const& path = winner.best(325,edit);
            if (path.count != best.score) throw std::logic_error("Divergent optimal paths");
            auto exact = bank.run(shape,boxes::exact(path.display));
            Number score = path.count;
            if (edit && &path == &winner.literal) score *= 325;
            Number chosen = edit ? exact.mass.score(325) : exact.mass.literal;
            Number total = edit ? c.mass.score(325) : c.mass.literal;
            if (total < chosen || chosen < score || !score) throw std::logic_error("Invalid scores");
            std::cout << begin << '\t' << end << '\t' << region.name << '\t' << region.r << '\t' << region.i
                << '\t' << (b ? "whole" : "clipped") << '\t' << (edit ? "spelling" : "literal")
                << '\t' << group.rows << '\t' << group.volume << '\t' << path.display << '\t' << path.words
                << '\t' << best.ties << '\t' << score << '\t' << chosen << '\t' << total << '\n';
        }
    }
}
}

int main(int argc, char** argv) {
    using namespace shortwords;
    if (argc < 4 || argc > 6) return 1;
    auto begin = std::stoul(argv[1]), end = std::stoul(argv[2]);
    if (begin >= end || end > sequenceCount) return 1;
    auto corpus = Corpus(spacing::data(argc-2,argv+2),{13});
    Lexicon index(corpus);
    std::cerr << index.bytes() << " bytes for projected tokens\n";
    Families families(read_pattern("z13").symbols,read_pattern("z32").symbols);
    std::vector<Group> all(families.cases.size());
    unsigned finished = 0;
    #pragma omp parallel
    {
        std::vector<Group> local(families.cases.size());
        Solver solver(index,corpus.tokens);
        #pragma omp for schedule(dynamic,32)
        for (unsigned code = begin; code < end; ++code) {
            auto v = letters(code);
            solver.start(v);
            for (auto const& row : families.regions(v)) {
                solver.fill(row.box);
                auto size = volume(row.box);
                auto mask = expand(v,row.box);
                for (auto j : row.indices) {
                    ++local[j].rows;
                    local[j].volume += size;
                }
                for (unsigned b = 0; b < 2; ++b) {
                    auto const& sheet = solver.run(row.box,b);
                    for (auto j : row.indices) local[j].modes[b].add(sheet,mask);
                }
            }
            unsigned processed;
            #pragma omp atomic capture
            processed = ++finished;
            if (processed%32768 == 0) std::cerr << processed << " completed assignments to repeated signs\n";
        }
        #pragma omp critical
        for (size_t j = 0; j < all.size(); ++j) all[j].combine(local[j]);
    }
    boxes::Store bank(corpus);
    std::cout << "begin\tend\tdomain\tradians\tinches\tboundary\tmodel\tsets\treadings\treading\tsegments\ttied_sets\tpath\tchosen\ttotal\n";
    for (size_t j = 0; j < all.size(); ++j)
        output(bank,families.cases[j],all[j],begin,end);
}
