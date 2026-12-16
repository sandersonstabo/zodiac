#include "../../src/short/regions.hpp"
#include <cassert>
#include <random>

using namespace shortwords;

void partition() {
    std::mt19937 rng(7256);
    auto domain = [&] {
        Domain d;
        for (auto& b : d) b = 1+rng()%15;
        return d;
    };
    auto contains = [](Domain const& row, Domain const& point) {
        for (unsigned i = 0; i < 4; ++i) if (!(point[i]&row[i])) return false;
        return true;
    };
    for (unsigned trial = 0; trial < 512; ++trial) {
        std::vector<Domain> rows;
        Union merged;
        for (unsigned j = 0; j < 6; ++j) {
            rows.push_back(domain());
            merged.add(rows.back());
        }
        unsigned exclusions = rng()%65536;
        LetterRule r{};
        for (unsigned set = 0; set < 16; ++set) {
            bool pass = !(exclusions & 1);
            for (unsigned active = set; active; active = (active-1)&set)
                pass &= !(exclusions & (1u<<active));
            if (pass) r.accepted |= 1u<<set;
        }
        auto allowed = domain();
        std::vector<Domain> parts;
        r.restrict(allowed,2,[&](auto d){parts.push_back(d);});
        for (unsigned id = 0; id < 256; ++id) {
            Domain point;
            unsigned mask = 0;
            for (unsigned i = 0; i < 4; ++i) {
                point[i] = 1u<<((id>>(2*i))&3);
                if (point[i] == 2) mask |= 1u<<i;
            }
            auto has = [&](auto const& d){return contains(d,point);};
            assert(std::ranges::any_of(rows,has) == std::ranges::count_if(merged.disjoint,has));
            assert((contains(allowed,point) && r.legal(mask)) == std::ranges::count_if(parts,has));
        }
    }
}

void fragments() {
    std::string x = "AENz0K0M0[NAM";
    std::string y = "C9J|#Ok[AMf8?ORTGX6FDVj%HCELzPW9";
    std::mt19937 rng(2101);
    for (auto [r,i] : {std::pair{0,0},{26,7},{1,13},{10,26},{15,23},{10,23},{12,19},{17,11}}) {
        Region region("test",x,y,r,i);
        std::array<char,128> pins{};
        bool coherent = true;
        auto bind = [&](char sign, char c) {
            coherent &= !pins[sign] || pins[sign] == c;
            pins[sign] = c;
        };
        auto place = [&](unsigned at, std::string_view unit) {
            for (size_t j = 0; j < unit.size(); ++j) bind(y[at+j-1],unit[j]);
        };
        if (r) {
            place(r,"RADIANS");
            place(i,"INCHES");
        }
        auto original = pins;
        bool consistent = coherent;
        for (int trial = 0; trial < 1300; ++trial) {
            Values v, w;
            pins = original;
            coherent = consistent;
            for (unsigned j = 0; j < 4; ++j) {
                auto take = [&](char sign) {
                    if (original[sign] && trial%4) return unsigned(original[sign]-'A');
                    return unsigned(rng()%(trial%2 ? 26 : 9));
                };
                v[j] = take(repeated[j]);
                w[j] = take(single[j]);
                bind(repeated[j],char(v[j]+'A'));
                bind(single[j],char(w[j]+'A'));
            }
            for (char c = 'A'; c <= 'Z'; ++c) {
                std::string group;
                for (unsigned j = 0; j < 128; ++j) if (pins[j] == c) group += char(j);
                if (!rotations_fit(group,x,y)) coherent = false;
            }
            unsigned total = 0;
            region.each(v,[&](auto row) {
                for (unsigned j = 0; j < 4; ++j) if (!(row[j]&(1u<<w[j]))) return;
                ++total;
            });
            assert(total == coherent);
        }
    }
}

int main() {
    partition();
    fragments();
}
