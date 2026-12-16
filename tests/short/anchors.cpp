#include "../../src/short/anchors.hpp"
#include <cassert>
#include <random>

using namespace shortwords;
using namespace shortwords::anchors;

int main() {
    std::mt19937 rng(96681);
    Ledger total;
    Curve anchors{}, repeatedCells{};
    std::array<std::pair<unsigned,unsigned>,8> pairs{};
    std::array<Curve,8> targets{};
    for (auto& [i,j] : pairs) {
        i = rng()%26;
        j = rng()%26;
    }
    for (unsigned trial = 0; trial<42; ++trial) {
        Values v = letters(rng()%sequenceCount);
        if (trial%2) v[0] = 0;
        if (trial%3) v[1] = 12;
        if (trial%4) v[2] = 14;
        if (trial%5) v[3] = 13;
        Domain d{};
        for (auto& item : d) item = rng()&alphabet;
        if (trial%7==0) d[3] = alphabet;
        if (trial%5==0) d[0] = alphabet;
        Ledger block;
        block.add(v,d);
        total.combine(block);
        for (auto e = d[0]; e; e &= e-1)
        for (auto z = d[1]; z; z &= z-1)
        for (auto k = d[2]; k; k &= k-1)
        for (auto h = d[3]; h; h &= h-1) {
            auto text = expand(v,{e&-e,z&-z,k&-k,h&-h});
            unsigned fixed = 0, direct = 0;
            for (unsigned i = 0; i<text.size(); ++i) if (i!=1 && i!=9) {
                bool miss = text[i] != (1u << ("AIMNOTONORMAN"[i]-'A'));
                fixed += miss;
                direct += miss && ((i>=3 && i<6) || i>=10);
            }
            ++anchors[direct];
            ++repeatedCells[fixed];
            for (unsigned i = 0; i<pairs.size(); ++i) {
                auto [r,c] = pairs[i];
                unsigned miss = (text[1]!=(1u<<r))+(text[9]!=(1u<<c));
                ++targets[i][fixed+miss];
            }
        }
    }
    assert(total.anchors==anchors && total.repeatedCells==repeatedCells);
    auto generated = total.spellings();
    for (unsigned i = 0; i<pairs.size(); ++i) {
        auto [r,c] = pairs[i];
        assert(generated[r*26+c]==targets[i]);
    }
}
