#include "../../src/attestation/cuts.hpp"

#include <cassert>
#include <random>

using namespace attestation;

Hits direct(std::string s) {
    Hits hits;
    auto record = [&](std::string const& x, Edit e, size_t p) {
        if (predicted(x)) hits.try_emplace(x,Match{e,p+1});
    };
    if (s.size() == 13) {
        if (predicted(s)) hits.emplace(s,Match{Edit::Exact,0});
        for (size_t i = 0; i < 13; ++i)
            for (char c = 'A'; c <= 'Z'; ++c) {
                auto x = s;
                x[i] = c;
                if (s[i] != c) record(x,Edit::Change,i);
            }
        for (size_t i = 0; i < 12; ++i) {
            auto x = s;
            std::swap(x[i],x[i+1]);
            if (s[i] != s[i+1]) record(x,Edit::Swap,i);
        }
    } else if (s.size() == 12) {
        for (size_t i = 0; i <= 12; ++i)
            for (char c = 'A'; c <= 'Z'; ++c) record(s.substr(0,i)+c+s.substr(i),Edit::Extra,i);
    } else {
        for (size_t i = 0; i < 14; ++i) record(s.substr(0,i)+s.substr(i+1),Edit::Missing,i);
    }
    return hits;
}

void compare(std::string const& s) {
    assert(near(s)==direct(s));
}

int main() {
    std::array<std::array<uint64_t,9>,8> counts{};
    std::mt19937 gen(8571);
    for (auto form : {Phrase::Single,Phrase::Double}) {
        readings(form,[&](std::string const& x) {
            assert(predicted(x));
            assert(bool(rules[2].accept(x)) != bool(rules[6].accept(x)));
            for (size_t i = 0; i < rules.size(); ++i) {
                Mask options = rules[i].accept(x);
                if (options) ++counts[i][std::popcount(options)];
            }
            if (gen()%16027) return;
            compare(x);
            for (size_t i = 0; i <= 13; ++i) {
                char c = char('A'+gen()%26);
                compare(x.substr(0,i)+c+x.substr(i));
                if (i == 13) break;
                compare(x.substr(0,i)+x.substr(i+1));
                auto y = x;
                y[i] = c;
                compare(y);
                if (i != 12) {
                    y = x;
                    std::swap(y[i],y[i+1]);
                    compare(y);
                }
            }
        });
    }
    std::array<std::array<uint64_t,9>,8> expected{{
        {0,514800},{0,158400},{0,2203200},{0,489600},
        {0,3240,12960,10080},{0,360,2880,3360},
        {0,0,0,0,0,6720,30240,34560,10080},{0,0,0,0,0,0,3360,7680,3360}
    }};
    assert(counts == expected);
}
