#include "../../src/attestation/diagnosis.hpp"
#include <cassert>
#include <random>
#include <set>

namespace {
using namespace attestation::diagnosis;

std::string fails(Key const& key, std::string x, std::string y) {
    std::string denied;
    for (char c : std::string("ABC")) {
        auto hide = [&](char s) {return key[s] != c;};
        auto u = x, v = y;
        std::erase_if(u,hide);
        std::erase_if(v,hide);
        if (u.empty() && v.empty()) continue;
        auto order = Pattern(u+v).distinct;
        std::ranges::sort(order);
        bool found = false;
        do {
            std::string loop = order;
            while (loop.size() < u.size()+v.size()+order.size()) loop += order;
            if (loop.find(u) != loop.npos && loop.find(v) != loop.npos) {
                found = true;
                break;
            }
        } while (std::next_permutation(order.begin(),order.end()));
        if (!found) denied += c;
    }
    return denied;
}

Cuts direct(Key const& key, std::string x, std::string y) {
    Cuts result;
    std::set<std::string> kept;
    for (size_t j = 0; j < y.size(); ++j) {
        auto changed = std::string(y).erase(j,1);
        if (fails(key,x,changed).empty()) {
            result.positions |= uint64_t(1) << j;
            result.repeated += changed.find(y[j]) != y.npos;
            kept.insert(changed);
        }
    }
    result.distinct = kept.size();
    return result;
}

Report inspect(Key const& key, std::string x, std::string y) {
    Report expected;
    expected.errors = fails(key,x,y);
    if (!expected.errors.empty()) {
        expected.longCuts = direct(key,x,y);
        expected.shortCuts = direct(key,y,x);
        return expected;
    }
    std::set<std::string> seen;
    for (char c : y) for (size_t i = 0; i <= y.size(); ++i) {
        auto w = std::string(y).insert(i,1,c);
        if (!seen.insert(w).second) continue;
        auto& d = expected.inserted[std::ranges::count(y,c) > 1];
        ++d.total;
        if (fails(key,x,w).empty()) continue;
        ++d.visible;
        auto repairs = direct(key,x,w);
        d.unique += repairs.distinct == 1;
        d.position += std::popcount(repairs.positions) == 1;
        d.choices += repairs.distinct;
    }
    return expected;
}
}

int main() {
    std::mt19937 rng(3215);
    for (int i = 0; i < 400; ++i) {
        Key key{};
        for (char c : std::string("abcde")) key[c] = 'A'+rng()%3;
        std::string x(rng()%5+1,'a'), y(rng()%7+1,'a');
        for (auto w : {&x,&y}) for (auto& s : *w) s += rng()%5;
        assert(inspect(key,x,y) == diagnose(key,x,y));
    }
}
