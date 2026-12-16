#include "thresholds.hpp"
#include "solver.hpp"
#include "../spacing/vocabulary.hpp"
#include <chrono>
#include <iostream>

namespace shortwords {
enum class Coverage { common, units, both };

struct Selection {
    Domain domain;
    Coverage coverage;

    bool includes(unsigned i) const {
        return coverage==Coverage::both || (i==0 ? coverage==Coverage::common : coverage==Coverage::units);
    }
};

using Population = std::vector<std::vector<Selection>>;
using Comparison = std::array<Group,2>;

Values cohort(unsigned index) {
    return letters(index/26+17576*(index%26));
}

Population eligibility() {
    Thresholds thresholds(units::actual());
    thresholds.build();
    Region source("common",thresholds.layout.x,thresholds.layout.y);
    Population rows(sequenceCount);
    #pragma omp parallel for schedule(dynamic,128)
    for (unsigned i = 0; i < sequenceCount; ++i) {
        auto v = cohort(i);
        auto& items = rows[i];
        source.each(v,[&](Domain const& d) {
            auto index = items.size();
            items.push_back({d,Coverage::common});
            for (auto const& choice : thresholds.ranges[thresholds.converter.code(v)]) {
                if (choice.cost) break;
                Domain part;
                for (unsigned k = 0; k < 4; ++k) part[k] = d[k]&choice.box[k];
                if (part==d) items[index].coverage = Coverage::both;
                else if (volume(part)) items.push_back({part,Coverage::units});
            }
        });
    }
    return rows;
}

Comparison evaluate(Population const& rows, Corpus const& corpus, Arrangement const& order) {
    Lexicon lex(corpus,order);
    Comparison combined;
    #pragma omp parallel
    {
        Solver solver(lex,corpus.tokens);
        Comparison local;
        #pragma omp for schedule(dynamic,64)
        for (unsigned i = 0; i < sequenceCount; ++i) {
            if (rows[i].empty()) continue;
            auto v = cohort(i);
            solver.start(v);
            for (auto const& item : rows[i]) {
                auto const& d = item.domain;
                solver.fill(d);
                auto mask = order.apply(expand(v,d));
                for (unsigned j = 0; j<2; ++j) if (item.includes(j)) {
                    ++local[j].rows;
                    local[j].volume += volume(d);
                }
                for (unsigned b = 0; b<2; ++b) {
                    auto const& sheet = solver.run(d,b);
                    for (unsigned j = 0; j<2; ++j) if (item.includes(j)) local[j].modes[b].add(sheet,mask);
                }
            }
        }
        #pragma omp critical
        for (unsigned k = 0; k<2; ++k) combined[k].combine(local[k]);
    }
    if (combined[0].volume!=128970316800ull || combined[1].volume!=23023311208ull)
        throw std::logic_error("Route changed the number of possible readings");
    return combined;
}

void report(boxes::Store& bank, std::string const& signs, Comparison const& result) {
    for (unsigned j = 0; j < 2; ++j) for (unsigned b = 0; b<2; ++b) for (bool edit : {false,true}) {
        auto const& group = result[j];
        auto const& mode = group.modes[b];
        auto const& best = mode.best(edit);
        boxes::Shape shape{13,bool(b),{}};
        auto expansion = bank.run(shape,best.row);
        auto const& path = expansion.best(325,edit);
        auto text = bank.run(shape,boxes::exact(path.display));
        Number chosen = edit ? text.mass.score(325) : text.mass.literal;
        Number total = edit ? mode.mass.score(325) : mode.mass.literal;
        Number score = path.count;
        if (edit && &path==&expansion.literal) score *= 325;
        if (path.count!=best.score || chosen<score || chosen>total || !score)
            throw std::logic_error("Route path did not match its language weight");
        std::cout << signs << '\t' << (j ? "union" : "common") << '\t' << (b ? "whole" : "clipped")
            << '\t' << (edit ? "spelling" : "literal") << '\t' << group.rows << '\t' << group.volume
            << '\t' << path.display << '\t' << path.words << '\t' << best.ties << '\t' << score << '\t'
            << chosen << '\t' << total << '\n';
    }
    std::cout.flush();
}
}

int main(int argc, char** argv) {
    using namespace shortwords;
    if (argc < 2 || argc > 4) return 1;
    auto rows = eligibility();
    Corpus corpus(spacing::data(argc,argv),{13});
    boxes::Store bank(corpus);
    std::string signs;
    std::cout << "signs\tdomain\tboundary\tmodel\tsets\treadings\treading\tsegments\ttied_sets\tpath\tchosen\ttotal\n";
    unsigned n = 0;
    while (std::cin >> signs) {
        auto start = std::chrono::steady_clock::now();
        auto result = evaluate(rows,corpus,Arrangement(signs));
        report(bank,signs,result);
        auto elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
        std::cerr << ++n << ' ' << signs << ' ' << elapsed << " seconds\n";
    }
    return !n || !std::cin.eof();
}
