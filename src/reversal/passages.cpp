#include "orders.hpp"
#include "route.hpp"
#include <iostream>
#include <set>
#if defined(_OPENMP)
#include <omp.h>
#endif

namespace reversal {
unsigned workers() {
#if defined(_OPENMP)
    return omp_get_max_threads();
#else
    return 1;
#endif
}

unsigned current() {
#if defined(_OPENMP)
    return omp_get_thread_num();
#else
    return 0;
#endif
}

std::ostream& operator<<(std::ostream& out, Count const& c) {
    return out << '\t' << c.direct << '\t' << c.one << '\t' << c.any << '\t' << c.extra();
}

Count compare(Count a, Count b) {
    return {a.direct >= b.direct,a.one >= b.one,a.any >= b.any};
}

struct Rank {
    Count inclusive{};
    unsigned extra = 0;
    void add(Count x, Count observed) {
        inclusive += compare(x,observed);
        extra += x.extra() >= observed.extra();
    }
};

void survey(std::string const& path, std::string const& pool, std::string const& destination) {
    Orders orders(read_pattern("z13").symbols);
    auto long_side = read_pattern("z32").symbols;
    auto input = documents(path,pool);
    std::vector<Subtotals> local(workers());
    std::ofstream result(destination+"/orders-"+pool+".tsv");
    if (!result) throw std::invalid_argument("Cannot write results");
#pragma omp parallel for schedule(static)
    for (unsigned i = 0; i < input.size(); ++i) {
        auto& out = local[current()];
        phrases(input[i],[&](Phrase const& phrase, unsigned) { out.process(orders,phrase); });
    }
    unsigned n = 0, near = 0, eligible = 0, moves = 0;
    uint64_t variants = 0;
    std::vector<Count> all(patterns);
    std::set<std::string> words, sources;
    for (auto const& totals : local) {
        for (unsigned i = 0; i < patterns; ++i) all[i] += totals.full[i].saved;
        n += totals.windows;
        near += totals.near;
        eligible += totals.eligible;
        moves += totals.moves;
        variants += totals.variants;
        for (auto const& hit : totals.regions.front().hits) words.insert(hit.word);
        for (auto const& [id,text] : totals.sources) sources.insert(text);
    }
    std::array<Combined,trials> checked{};
    std::array<Count,trials> partial{};
#pragma omp parallel for schedule(dynamic)
    for (unsigned i = 0; i < trials; ++i) {
        UnitCheck test(orders.sample[i].signs,long_side);
        for (auto const& totals : local) {
            auto const& region = totals.regions[i];
            checked[i] += test.run(region.hits);
            partial[i] += region.tolerance.saved;
        }
    }
    result << "index\tsigns\tpattern";
    for (auto name : {"exact","near","cycle","units","both"})
        for (auto column : {"direct","one","any","extra"}) result << '\t' << name << "_" << column;
    result << '\n';
    for (unsigned i = 0; i < trials; ++i) {
        auto const& row = orders.sample[i];
        auto const& c = checked[i];
        if (c.exact != all[row.id]) throw std::logic_error("Unlabeled pattern and order counts differ");
        result << i << '\t' << row.signs << '\t' << row.id << c.exact << partial[i] << c.cycling
               << c.direct_units << c.any_units << '\n';
    }
    if (!result.flush()) throw std::runtime_error("Cannot save comparison");
    auto observed = all[orders.sample.front().id];
    Rank rank;
    for (auto c : all) rank.add(c,observed);
    std::cout << pool << '\t' << input.size() << '\t' << n << '\t' << near << '\t' << eligible
              << '\t' << variants << '\t' << moves << '\t' << sources.size() << '\t' << words.size()
              << observed << '\t' << rank.inclusive.direct << '\t' << rank.inclusive.one << '\t'
              << rank.inclusive.any << '\t' << rank.extra << std::endl;
}

void assess(std::string const& kind, unsigned offset, std::string const& signs, Phrase const& phrase,
            std::string const& truth, bool show) {
    Pattern pattern(signs);
    unsigned candidates = 0, exact = 0, near = 0, turns = 0, correct = 0;
    phrase.orientations([&](auto const& word, unsigned n) {
        ++candidates;
        if (word == truth) {
            ++correct;
            turns = n;
        }
        unsigned cost = 0;
        for (auto c : pattern.distinct) {
            unsigned frequencies[26]{}, size = 0, most = 0;
            for (unsigned i = 0; i < extent; ++i) if (signs[i] == c) {
                ++size;
                most = std::max(most,++frequencies[word[i]-'A']);
            }
            cost += size-most;
        }
        exact += cost == 0;
        near += cost <= 1;
    });
    if (correct != 1 || !pattern.matches(truth)) throw std::logic_error("Lost planted text");
    std::cout << kind << '\t' << offset+1 << '\t' << turns << '\t' << signs.size()-pattern.distinct.size()
              << '\t' << candidates << '\t' << exact << '\t' << near << '\t' << pattern.matches(phrase.text)
              << '\t' << (show ? truth : "-") << '\n';
}

void controls(std::string const& path) {
    auto texts = documents(path,"solved");
    std::cout << "source\tstart\tturns\tconstraints\toptions\texact\tnear\tprinted\ttruth\n";
    auto final = read_pattern("z340").symbols.substr(306);
    phrases("LIFE WILL BE AN EASY ONE IN PARADICE DEATH",[&](auto const& phrase, unsigned at) {
        auto signs = final.substr(at,extent);
        assess("tail",at,signs,phrase,Solution("z340").decode(signs),true);
    });
    for (auto code : {"z340","z408"}) {
        auto r = reading_order(code);
        auto signs = in_order(read_pattern(code).symbols.substr(0,r.size()),r);
        auto truth = Solution(code).decode(signs);
        auto pos = std::ranges::find_if(texts,[&](std::string line) {
            std::erase(line,' ');
            return line == truth;
        });
        if (pos == texts.end()) throw std::invalid_argument("Passages differ from archived solution");
        phrases(*pos,[&](auto const& phrase, unsigned at) {
            auto block = signs.substr(at,extent);
            assess(code,at,block,phrase,phrase.text,false);
            for (auto [start,length] : phrase.movable) {
                if (length != 2 && length != 3 && length != 4 && length != 8) continue;
                auto transposed = block;
                std::reverse(transposed.begin()+start,transposed.begin()+start+length);
                assess(std::string(code)+"-flip",at,transposed,phrase,Solution(code).decode(transposed),false);
            }
        });
    }
}
}

int main(int argc, char** argv) {
    if (argc == 2) reversal::controls(argv[1]);
    else if (argc >= 4) {
        std::cout << "sample\tdocs\twindows\tpossible_near\tpossible_exact\tvariants\tmovable"
                     "\tsources\tstrings\tdirect\tone\tany\textra\trank_direct\trank_one\trank_any\trank_extra\n";
        for (int i = 3; i < argc; ++i) reversal::survey(argv[1],argv[i],argv[2]);
    } else return 1;
    return std::cout ? 0 : 2;
}
