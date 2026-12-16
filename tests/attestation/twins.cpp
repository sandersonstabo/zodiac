#include "../../src/attestation/twins.hpp"
#include <cassert>
#include <random>
#include <set>

namespace {
using namespace attestation::diagnosis;

bool legal(Key const& key, std::string_view x, std::string_view y) {
    for (char a = 'A'; a <= 'E'; ++a) {
        Column col{pick(key,x,a),pick(key,y,a)};
        if (!col.holds()) return false;
    }
    return true;
}

void verify(Key const& key, std::string const& x, std::string const& y) {
    std::set<std::string> expected;
    for (char c : y) if (x.find(c) == x.npos && std::ranges::count(y,c) == 1)
        for (size_t i = 0; i <= y.size(); ++i) expected.insert(std::string(y).insert(i,1,c));
    duplicate(key,x,y,[&](Duplicate const& r, std::string const& z) {
        assert(expected.erase(z) == 1);
        assert(std::string(z).erase(r.inserted,1) == y);
        char c = z[r.inserted];
        assert(r.first == z.find(c) && r.second == z.rfind(c));
        auto a = key[c];
        assert(r.shared == !pick(key,x,a).empty());
        auto u = std::string(z).erase(r.first,1), v = std::string(z).erase(r.second,1);
        assert(r.same == (pick(key,u,a) == pick(key,v,a)));
        assert(r.detected != legal(key,x,z));
        if (!r.detected) return;
        std::set<std::string> words;
        uint64_t mask = 0;
        for (size_t i = 0; i < z.size(); ++i) {
            auto w = std::string(z).erase(i,1);
            if (!legal(key,x,w)) continue;
            mask |= uint64_t(1)<<i;
            words.insert(w);
        }
        assert(r.solutions.positions == mask);
        assert(r.solutions.distinct == words.size());
        assert(r.both() == (words.contains(u) && words.contains(v)));
        assert(r.only() == (r.both() && std::popcount(mask) == 2));
    });
    assert(expected.empty());
}
}

int main() {
    std::mt19937 rng(333);
    for (int i = 0; i < 400; ++i) {
        Key key{};
        for (char c = 'a'; c <= 'i'; ++c) key[c] = 'A'+rng()%5;
        std::string x(4,'a'), y(7,'a');
        for (auto p : {&x,&y}) for (auto& c : *p) c += rng()%9;
        if (legal(key,x,y)) verify(key,x,y);
    }
}
