#pragma once

#include "counter.hpp"
#include <map>

namespace mass {
struct Placement {
    unsigned kind;
    unsigned index;
};

struct Match {
    Pins pin;
    std::vector<Placement> selected;
    std::array<unsigned,2> counts{};
};

using Position = std::pair<unsigned,unsigned>;
using Counts = std::map<Position,mpz_class>;

inline bool overlap(std::string_view a, std::string_view b) {
    for (unsigned i = 1; i <= std::min(a.size(),b.size()); ++i)
        if (a.substr(a.size()-i) == b.substr(0,i) && (i != a.size() || i != b.size())) return true;
    return false;
}

class Appearances {
    std::string signs;
    std::array<std::string,2> words;

    template<class Visit>
    void extend(Match const& item, unsigned start, Visit& visit) const {
        visit(item);
        for (unsigned i = start; i < signs.size(); ++i) {
            for (unsigned j = 0; j < 2; ++j) {
                auto const& word = words[j];
                if (i+word.size() > signs.size()) continue;
                Match next(item);
                if (!next.pin.add(std::string_view(signs).substr(i,word.size()),word)) continue;
                next.selected.push_back({j,i});
                ++next.counts[j];
                extend(next,i+word.size(),visit);
            }
        }
    }

public:
    Appearances(std::string y, std::string a, std::string b)
        : signs(std::move(y)), words{std::move(a),std::move(b)} {
        for (auto const& word : words) {
            if (word.empty() || !std::ranges::all_of(word,uppercase))
                throw std::invalid_argument("Invalid word");
            for (auto const& other : words)
                if (overlap(word,other) || (&word != &other && word.find(other) != word.npos))
                    throw std::invalid_argument("Words can overlap");
        }
    }

    template<class Visit>
    void each(Pins const& fixed, Visit visit) const {
        extend({fixed,{},{}},0,visit);
    }
};

inline mpz_class choose(unsigned n, unsigned k) {
    mpz_class result;
    mpz_bin_uiui(result.get_mpz_t(),n,k);
    return result;
}

inline Counts exact(Counts const& selected) {
    Counts result;
    for (auto const& [p,n] : selected) {
        auto [r,s] = p;
        for (unsigned a = 0; a <= r; ++a)
            for (unsigned b = 0; b <= s; ++b) {
                mpz_class factor = choose(r,a)*choose(s,b);
                if ((r+s-a-b)%2) result[{a,b}] -= n*factor;
                else result[{a,b}] += n*factor;
            }
    }
    for (auto const& [p,n] : result)
        if (n < 0) throw std::logic_error("Inconsistent selected appearance counts");
    return result;
}

struct CountsByStart {
    Counts selected;
    Counts placements;

    void record(Match const& item, mpz_class const& ways) {
        auto [a,b] = item.counts;
        selected[{a,b}] += ways;
        if (a == 1 && b == 1) {
            auto left = item.selected[0], right = item.selected[1];
            if (left.kind) std::swap(left,right);
            placements[{left.index+1,right.index+1}] += ways;
        }
    }
};
}
