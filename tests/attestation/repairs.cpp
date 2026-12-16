#include "../../src/attestation/repairs.hpp"
#include <cassert>
#include <random>

namespace {
using namespace attestation::positions;

std::array<std::string,26> classes(Repair const& r) {
    std::array<std::string,26> groups;
    for (size_t j = 0; j < r.text.size(); ++j)
        if (r.signsY.find(r.signsY[j]) == j) groups[r.text[j]-'A'] += r.signsY[j];
    return groups;
}

void direct(Repairs const& t, Sites sites) {
    auto [a,e,m,h,z] = sites;
    std::string x{signs[a],signs[e],'N',signs[z],'0','K','0',signs[m],'0',signs[h],'N',signs[a],signs[m]};
    auto masks = t.classify(sites);
    for (size_t i = 0; i < t.rows.size(); ++i) {
        auto const& r = t.rows[i];
        auto groups = classes(r);
        size_t spare = 0;
        for (char c : Pattern(x).distinct) if (r.signsY.find(c) == std::string::npos) {
            while (!groups.at(spare).empty()) ++spare;
            groups[spare].push_back(c);
        }
        bool legal = true, simple = true;
        for (auto const& g : groups) {
            if (!rotations_fit(g,x,r.signsY)) legal = false;
            simple &= std::ranges::count_if(g,[&](char s){return x.find(s) != std::string::npos;}) <= 1;
        }
        assert(bool((masks[0] >> i)&1) == legal);
        assert(bool((masks[1] >> i)&1) == (legal && simple));
    }
}
}

int main() {
    std::mt19937 rng(63152);
    auto slots = singleton();
    for (int run = 0; run < 3; ++run) {
        Repairs t;
        while (t.rows.size() < 128) {
            std::string y(signs);
            switch (rng()%5) {
                case 0: y.erase(rng()%32,1); break;
                case 1: y.replace(rng()%32,1,1,"N0K~"[rng()%4]); break;
                case 2: y.insert(rng()%33,1,"N0K~"[rng()%4]); break;
                case 3: y[rng()%32] = signs[rng()%32]; break;
                default: std::swap(y[5],y[rng()%32]); break;
            }
            std::array<char,128> key{};
            int width = 9+rng()%12;
            for (char s : Pattern(y).distinct) key[s] = 'A'+rng()%width;
            std::string text;
            for (char s : y) text += key[s];
            Repair r{"","","",y,text};
            bool possible = true;
            for (auto const& g : classes(r)) possible &= rotations_fit(g,"",y);
            bool kept = t.add(r);
            assert(kept == possible);
        }
        direct(t,actual);
        for (int i = 0; i < 180; ++i) {
            std::shuffle(slots.begin(),slots.end(),rng);
            Sites p;
            std::copy_n(slots.begin(),5,p.begin());
            direct(t,p);
        }
    }
}
