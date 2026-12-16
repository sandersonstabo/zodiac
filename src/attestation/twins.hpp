#pragma once

#include "diagnosis.hpp"
#include <utility>

namespace attestation::diagnosis {
struct Duplicate {
    size_t inserted, first, second;
    bool same, shared, detected;
    Cuts solutions;

    bool both() const {
        return detected && (solutions.positions & (uint64_t(1)<<first)) && (solutions.positions & (uint64_t(1)<<second));
    }

    bool only() const {
        return both() && std::popcount(solutions.positions) == 2;
    }
};

inline std::string pick(Key const& key, std::string_view text, char a) {
    std::string word;
    for (char c : text) if (key[c] == a) word.push_back(c);
    return word;
}

template<class F>
void duplicate(Key const& key, std::string_view x, std::string_view y, F add) {
    if (y.size() > 63) throw std::invalid_argument("Too many positions");
    for (size_t j = 0; j < y.size(); ++j) {
        auto c = y[j];
        if (x.find(c)!=x.npos || y.find(c)!=y.rfind(c)) continue;
        auto a = key[c];
        auto shortPart = pick(key,x,a);
        std::string z(y);
        for (size_t i = 0; i <= y.size(); ++i) {
            if (i == j+1) continue;
            z.insert(i,1,c);
            Column group{shortPart,pick(key,z,a)};
            size_t left = z.find(c), right = z.rfind(c);
            bool same = group.y.rfind(c) == group.y.find(c)+1;
            Duplicate r{i,left,right,same,!shortPart.empty(),!group.holds(),{}};
            if (r.detected) {
                r.solutions = fixes(key,group,z,a,false);
                if (!(r.solutions.positions & (uint64_t(1) << i))) throw std::logic_error("No original repair");
                if (r.same && !r.both()) throw std::logic_error("Inconsistent adjacent projection");
            }
            add(r,z);
            z.erase(i,1);
        }
    }
}

struct Recovery {
    size_t total = 0, detected = 0, recovered = 0, located = 0, either = 0, only = 0, identical = 0;
    size_t tied = 0, onlyIdentical = 0, left = 0, right = 0, firstIdentical = 0;

    void count(Duplicate const& r) {
        ++total;
        identical += r.same;
        if (!r.detected) return;
        ++detected;
        recovered += r.solutions.distinct == 1;
        located += std::popcount(r.solutions.positions) == 1;
        either += r.both();
        only += r.only();
        tied += r.same;
        onlyIdentical += r.only() && r.same;
        firstIdentical += r.only() && r.same && r.inserted == r.first;
        left += r.only() && r.inserted == r.first;
        right += r.only() && r.inserted == r.second;
    }

    void emit(std::ostream& out) const {
        out << '\t' << total << '\t' << detected << '\t' << recovered << '\t' << located
            << '\t' << either << '\t' << only << '\t' << identical << '\t' << tied
            << '\t' << onlyIdentical << '\t' << left << '\t' << right << '\t' << firstIdentical;
    }
};
}
