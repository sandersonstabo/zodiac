#pragma once
#include "directions.hpp"
#include "phrases.hpp"
#include <random>

namespace reversal {
constexpr unsigned trials = 1024;

struct Constraint {
    std::array<unsigned,3> triple{};
    std::array<std::array<unsigned,2>,3> pair{};

    explicit Constraint(Shape const& shape) {
        auto read = [](unsigned group, auto& slots) {
            for (auto& p : slots) {
                p = std::countr_zero(group);
                group &= group-1;
            }
        };
        read(shape.triple,triple);
        for (unsigned j = 0; j < 3; ++j) read(shape.pair[j],pair[j]);
    }

    unsigned cost(std::string_view word) const {
        auto a = word[triple[0]], b = word[triple[1]], c = word[triple[2]];
        unsigned n = a == b ? c != a : 1 + (c != a && c != b);
        for (auto [i,j] : pair) n += word[i] != word[j];
        return n;
    }
};

struct Sample {
    std::string signs;
    unsigned id;
    Constraint rule;
};

struct Orders {
    PatternMap map;
    std::vector<Sample> sample;
    std::array<std::vector<unsigned>,pairs*pairs> index;

    explicit Orders(std::string const& x) {
        std::mt19937_64 generator(0x5A31335A3332ULL);
        auto draw = [&](uint64_t n) {
            uint64_t x;
            do x = generator(); while (x < -n%n);
            return x%n;
        };
        for (unsigned i = 0; i < trials; ++i) {
            auto order = x;
            if (i) for (unsigned j = extent; j > 1; --j) std::swap(order[j-1],order[draw(j)]);
            Shape shape(order);
            sample.push_back({order,map.index(shape),Constraint(shape)});
            for (unsigned a = 0; a < 3; ++a) for (unsigned b = a+1; b < 3; ++b)
                index[pairs*map.small[shape.pair[a]]+map.small[shape.pair[b]]].push_back(i);
        }
    }
};

struct Count {
    unsigned direct = 0, one = 0, any = 0;

    void add(unsigned n) {
        direct += n == 0;
        one += n <= 1;
        ++any;
    }

    Count& operator+=(Count const& other) {
        direct += other.direct;
        one += other.one;
        any += other.any;
        return *this;
    }

    unsigned extra() const { return any-direct; }
    bool operator==(Count const&) const = default;
};

struct Once {
    unsigned last = 0;
    Count saved;

    void record(unsigned id, unsigned n) {
        if (last != id) {
            last = id;
            saved.add(n);
        }
    }
};

struct Hit {
    unsigned occurrence;
    unsigned turns;
    std::string word;
};

struct Region {
    std::vector<Hit> hits;
    Once tolerance;
    uint64_t last = 0;
};

struct Subtotals {
    std::vector<Once> full = std::vector<Once>(patterns);
    std::vector<Region> regions = std::vector<Region>(trials);
    unsigned windows = 0, near = 0, eligible = 0, moves = 0;
    uint64_t variants = 0;
    std::vector<std::pair<unsigned,std::string>> sources;

    void process(Orders const& orders, Phrase const& phrase) {
        ++windows;
        moves += phrase.movable.size();
        variants += 1u << phrase.movable.size();
        auto fits = feasibility(phrase.text);
        if (fits == Feasibility::too_far) return;
        ++near;
        bool enough = fits == Feasibility::exact;
        eligible += enough;
        uint64_t epoch = uint64_t{windows} << 8;
        phrase.orientations([&](std::string const& word, unsigned turns) {
            ++epoch;
            auto check = [&](unsigned a, unsigned b) {
                for (auto n : orders.index[a*pairs+b]) {
                    auto& region = regions[n];
                    if (region.last == epoch) continue;
                    region.last = epoch;
                    unsigned cost = orders.sample[n].rule.cost(word);
                    if (cost <= 1) region.tolerance.record(windows,turns);
                    if (cost == 0) {
                        if (!n && (sources.empty() || sources.back().first != windows))
                            sources.emplace_back(windows,phrase.spaced());
                        region.hits.push_back({windows,turns,word});
                    }
                }
            };
            auto found = [&](unsigned i) { full[i].record(windows,turns); };
            Coincidences(word).enumerate(orders.map,enough,check,found);
        });
    }
};

struct Combined {
    Count exact, cycling, direct_units, any_units;
    Combined& operator+=(Combined const& rest) {
        exact += rest.exact;
        cycling += rest.cycling;
        direct_units += rest.direct_units;
        any_units += rest.any_units;
        return *this;
    }
};

inline bool supported(std::string const& x, std::string const& y, std::string const& word) {
    for (unsigned j = 0; j < x.size(); ++j) {
        if (word.find(word[j]) != j) continue;
        std::string group;
        for (unsigned k = j; k < x.size(); ++k)
            if (word[k] == word[j] && group.find(x[k]) == x.npos) group += x[k];
        if (!rotations_fit(group,x,y)) return false;
    }
    return true;
}

class UnitCheck {
    std::string x, y;
    std::array<std::unique_ptr<units::Tables>,4> indexes;

    bool good(std::string const& text, unsigned order) {
        auto& index = indexes[order];
        if (!index) {
            units::Layout layout(x,y,(order & 1) ? "SNAIDAR" : "RADIANS",(order & 2) ? "SEHCNI" : "INCHES");
            index = std::make_unique<units::Tables>(std::move(layout));
        }
        return !index->evaluate(text).second.empty();
    }

public:
    UnitCheck(std::string first, std::string second): x(std::move(first)),y(std::move(second)) {}

    enum class Stage { plain, cycling, reversed, ordinary };

    Stage evaluate(std::string const& word) {
        if (!supported(x,y,word)) return Stage::plain;
        if (good(word,0)) return Stage::ordinary;
        if (good(word,1) || good(word,2) || good(word,3)) return Stage::reversed;
        return Stage::cycling;
    }

    Combined run(std::vector<Hit> const& hits) {
        Once exact, rotation, fwd, any;
        for (auto const& h : hits) {
            exact.record(h.occurrence,h.turns);
            if (!supported(x,y,h.word)) continue;
            rotation.record(h.occurrence,h.turns);
            if (good(h.word,0)) fwd.record(h.occurrence,h.turns);
            else if (any.last == h.occurrence || !(good(h.word,1) || good(h.word,2) || good(h.word,3))) continue;
            any.record(h.occurrence,h.turns);
        }
        return {exact.saved,rotation.saved,fwd.saved,any.saved};
    }
};
}
