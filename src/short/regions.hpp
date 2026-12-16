#pragma once

#include "../rotation.hpp"
#include "../spacing/lexicon.hpp"
#include <functional>

namespace shortwords {
using spacing::alphabet;
using Domain = std::array<uint32_t,4>;
using Values = std::array<unsigned,4>;
using Mask = std::array<uint32_t,13>;

inline constexpr std::string_view repeated = "AN0M", single = "EzK[";
inline constexpr unsigned sequenceCount = 26*26*26*26;

inline Values letters(unsigned code) {
    return {code/17576,code/676%26,code/26%26,code%26};
}

inline Mask expand(Values const& v, Domain const& d) {
    auto a = 1u<<v[0], n = 1u<<v[1], b = 1u<<v[2], m = 1u<<v[3];
    return {a,d[0],n,d[1],b,d[2],b,m,b,d[3],n,a,m};
}

inline uint64_t volume(Domain const& box) {
    uint64_t result = 1;
    for (auto mask : box) result *= std::popcount(mask);
    return result;
}

inline void outside(Domain a, Domain const& b, std::vector<Domain>& result) {
    for (size_t i = 0; i < a.size(); ++i) {
        if (!(a[i]&b[i])) {
            result.push_back(a);
            return;
        }
    }
    for (size_t i = 0; i < a.size(); ++i) {
        if (auto diff = a[i] & ~b[i]) {
            auto part = a;
            part[i] = diff;
            result.push_back(part);
            a[i] &= b[i];
        }
    }
}

class Union {
    std::vector<Domain> current, scratch;
public:
    std::vector<Domain> disjoint;

    void add(Domain const& d) {
        current.clear();
        current.push_back(d);
        for (auto const& existing : disjoint) {
            scratch.clear();
            for (auto const& part : current) outside(part,existing,scratch);
            current.swap(scratch);
            if (current.empty()) return;
        }
        disjoint.insert(disjoint.end(),current.begin(),current.end());
    }
};

struct LetterRule {
    uint16_t accepted;

    bool legal(unsigned set) const { return accepted & (1u<<set); }

    template<typename Fn>
    void restrict(Domain row, uint32_t mark, Fn const& emit) const {
        unsigned required = 0, possible = 0;
        for (unsigned i = 0; i < 4; ++i) {
            if (row[i] == mark) required |= 1u<<i;
            if (row[i]&mark) possible |= 1u<<i;
        }
        if (!legal(required)) return;
        unsigned flexible = possible & ~required;
        for (unsigned f = flexible; f; f &= f-1) {
            unsigned i = std::countr_zero(f);
            if (!legal(required|(1u<<i))) {
                row[i] &= ~mark;
                possible &= ~(1u<<i);
            }
        }
        if (legal(possible)) {
            emit(row);
            return;
        }
        unsigned conflict = possible;
        for (unsigned f = possible & ~required; f; f &= f-1) {
            unsigned removed = conflict & ~(1u<<std::countr_zero(f));
            if (!legal(removed)) conflict = removed;
        }
        unsigned i = std::countr_zero(conflict & ~required);
        Domain included = row;
        included[i] = mark;
        restrict(included,mark,emit);
        row[i] &= ~mark;
        restrict(row,mark,emit);
    }
};

struct Region {
    std::string name;
    unsigned r, i;
    std::array<std::array<LetterRule,16>,26> allowed{};
    Domain starts{alphabet,alphabet,alphabet,alphabet};
    Domain terms{alphabet,alphabet,alphabet,alphabet};
    bool viable = true;

    Region(std::string label, std::string_view x, std::string_view y, unsigned radians = 0,
           unsigned inches = 0) : name(std::move(label)), r(radians), i(inches) {
        if (x != "AENz0K0M0[NAM") throw std::invalid_argument("Unexpected short sign pattern");
        std::array<char,128> pinned{};
        auto add = [&](unsigned start, std::string_view word) {
            for (unsigned j = 0; j < word.size(); ++j) {
                auto& c = pinned.at(y.at(start+j-1));
                if (c && c != word[j]) viable = false;
                c = word[j];
            }
        };
        if (r || i) {
            if (!r || !i || !(i+6<=r || r+7<=i)) throw std::invalid_argument("Invalid unit positions");
            add(r,"RADIANS");
            add(i,"INCHES");
        }
        if (!viable) return;
        for (unsigned j = 0; j < 4; ++j) {
            if (char c = pinned[repeated[j]]) starts[j] = 1u<<(c-'A');
            if (char c = pinned[single[j]]) terms[j] = 1u<<(c-'A');
        }
        for (unsigned c = 0; c < 26; ++c) {
            std::string forced;
            for (unsigned sign = 0; sign < 128; ++sign)
                if (pinned[sign] == c+'A') forced += char(sign);
            if (!rotations_fit(forced,x,y)) {
                viable = false;
                return;
            }
            for (unsigned base = 0; base < 16; ++base) {
                for (unsigned extra = 0; extra < 16; ++extra) {
                    auto members = forced;
                    for (auto sign : subset(repeated,base)+subset(single,extra))
                        if (members.find(sign) == std::string::npos) members += sign;
                    if (rotations_fit(members,x,y)) allowed[c][base].accepted |= 1u<<extra;
                }
            }
        }
    }

    template<typename Fn>
    void each(Values const& v, Fn const& emit) const {
        if (!viable) return;
        std::array<unsigned,26> used{};
        for (unsigned j = 0; j < 4; ++j) {
            if (!(starts[j]&(1u<<v[j]))) return;
            used[v[j]] |= 1u<<j;
        }
        for (auto c : v) if (!allowed[c][used[c]].legal(0)) return;
        auto visit = [&](auto const& self, unsigned pos, Domain const& d) -> void {
            while (pos < 26 && allowed[pos][used[pos]].accepted == 65535) ++pos;
            if (pos == 26) {
                emit(d);
                return;
            }
            allowed[pos][used[pos]].restrict(d,1u<<pos,[&](Domain const& part){ self(self,pos+1,part); });
        };
        visit(visit,0,terms);
    }
};

struct Entry {
    Domain box;
    std::vector<size_t> indices;
};

struct Families {
    std::vector<Region> cases;
    static constexpr size_t direct = 0, isolated = 1, common = 2, units = 3, individual = 4;

    Families(std::string const& x, std::string const& y) {
        cases.emplace_back("direct",x,"");
        cases.emplace_back("isolated",x,"");
        cases.emplace_back("common",x,y);
        cases.emplace_back("union",x,y);
        for (unsigned r = 1; r <= 26; ++r) for (unsigned i = 1; i <= 27; ++i) {
            if (r+7 > i && i+6 > r) continue;
            Region region("placement",x,y,r,i);
            if (region.viable) cases.push_back(std::move(region));
        }
    }

    std::vector<Entry> regions(Values const& v) const {
        std::vector<Entry> entries;
        auto add = [&](Domain const& row, size_t index) {
            for (auto& e : entries) {
                if (e.box == row) {
                    e.indices.push_back(index);
                    return;
                }
            }
            entries.push_back({row,{index}});
        };
        add({alphabet,alphabet,alphabet,alphabet},direct);
        cases[isolated].each(v,[&](Domain const& row){add(row,isolated);});
        cases[common].each(v,[&](Domain const& row){add(row,common);});
        if (entries.size() == 1) return entries;
        for (size_t j = individual; j < cases.size(); ++j)
            cases[j].each(v,[&](Domain const& row){add(row,j);});
        Union combined;
        std::vector<Domain> distinct;
        for (auto const& row : entries)
            if (row.indices.back() >= individual) distinct.push_back(row.box);
        std::ranges::sort(distinct,[](Domain const& a, Domain const& b){return volume(a)>volume(b);});
        for (auto const& row : distinct) combined.add(row);
        for (auto const& row : combined.disjoint) add(row,units);
        return entries;
    }
};
}
