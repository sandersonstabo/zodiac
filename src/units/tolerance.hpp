#pragma once

#include "inventory.hpp"
#include <unordered_map>
#include <unordered_set>
#include <memory>

namespace units {
using Set = uint64_t;
using Family = std::array<Set,labels+1>;

struct Hash {
    size_t operator()(Family const& f) const {
        size_t result = 0;
        for (Set mask : f) result = result*0x9e3779b97f4a7c15ULL + mask;
        return result;
    }
};

struct Alternatives {
    unsigned trials{}, consistent{}, unique{};
    std::vector<Family> retained;
};

inline unsigned weight(Family const& family) {
    unsigned sum = 0;
    for (Set q : family) sum += std::popcount(q);
    return sum;
}

inline bool subset_of(Family const& a, Family const& b) {
    for (unsigned i = 0; i <= residual; ++i) if (a[i] & ~b[i]) return false;
    return true;
}

class Forms {
    Layout layout;
    std::vector<unsigned> members;
    std::vector<Set> apart, contain;
    std::unordered_map<std::string,Set> complements;

    Set compatible_with(std::string const& additional) {
        auto [entry,inserted] = complements.try_emplace(additional,0);
        if (inserted) {
            for (unsigned j = 0; j < members.size(); ++j) {
                auto combined = subset(layout.old,members[j])+additional;
                if (rotations_fit(combined,layout.x,layout.y)) entry->second |= Set{1} << j;
            }
        }
        return entry->second;
    }

    std::optional<Family> summarize(Placement const& placement) {
        auto data = layout.read(placement);
        if (!data.accepts) return {};
        Family candidate{};
        candidate[residual] = apart[data.locked];
        for (unsigned c = 0; c < layout.alphabet.size(); ++c) {
            auto fixed = data.fixed[c];
            auto const& extra = data.extra[c];
            if (!rotations_fit(extra,layout.x,layout.y)) return {};
            candidate[c] = apart[data.locked ^ fixed] & contain[fixed] & compatible_with(extra);
            if (fixed && !candidate[c]) return {};
        }
        return candidate;
    }

public:
    std::vector<unsigned> index;

    explicit Forms(Layout source) : layout(std::move(source)), apart(1u << layout.old.size()),
        contain(apart.size()), index(apart.size(),64) {
        for (unsigned g = 1; g < apart.size(); ++g) {
            if (!rotations_fit(subset(layout.old,g),layout.x,layout.y)) continue;
            unsigned j = members.size();
            if (j >= 64) throw std::length_error("Too many possible sign groups");
            index[g] = j;
            members.push_back(g);
            for (unsigned i = 0; i < apart.size(); ++i) {
                if (!(i & g)) apart[i] |= Set{1} << j;
                if ((i & g)==i) contain[i] |= Set{1} << j;
            }
        }
    }

    Alternatives generate(unsigned order, unsigned changes, unsigned preserve = 0) {
        Alternatives stats;
        std::unordered_set<Family,Hash> available;
        for (auto entry : layout.positions.at(order)) {
            auto omit = [&](auto& self, unsigned from, unsigned left) -> void {
                if (!left) {
                    ++stats.trials;
                    if (auto family = summarize(entry)) {
                        ++stats.consistent;
                        available.insert(*family);
                    }
                    return;
                }
                for (unsigned i = from; i+left <= entry.text.size(); ++i) {
                    if (entry.text[i] == '.') continue;
                    char old = std::exchange(entry.text[i],'.');
                    self(self,i+1,left-1);
                    entry.text[i] = old;
                }
            };
            omit(omit,preserve,changes);
        }
        stats.unique = available.size();
        std::vector<std::pair<unsigned,Family>> ranked;
        for (auto const& f : available) ranked.emplace_back(weight(f),f);
        std::ranges::sort(ranked,std::greater{});
        for (auto const& [volume,f] : ranked) {
            if (std::ranges::none_of(stats.retained,[&](auto const& x) { return subset_of(f,x); }))
                stats.retained.push_back(f);
        }
        return stats;
    }
};

template<unsigned N>
struct Routes {
    std::array<Set,N> bits{};
    bool any() const {
        Set u = 0;
        for (Set mask : bits) u |= mask;
        return u != 0;
    }

    Routes operator&(Routes const& other) const {
        Routes result;
        for (unsigned j = 0; j < N; ++j) result.bits[j] = bits[j] & other.bits[j];
        return result;
    }
};

template<unsigned N>
class Cover {
    using Options = Routes<N>;
    std::array<std::array<Options,labels+1>,64> permitted{};
    Options all;
    unsigned sizes;
    std::vector<unsigned> const& index;

    Quantity traverse(std::vector<unsigned> const& partition, unsigned next, Options const& active,
                      unsigned choices, unsigned rest) const {
        if (!active.any()) return 0;
        if (next == partition.size()) return 1;
        auto const& row = permitted[index[partition[next]]];
        Quantity n = 0;
        for (unsigned names = choices; names; names &= names-1) {
            unsigned i = std::countr_zero(names);
            n += traverse(partition,next+1,active & row[i],choices ^ (1u << i),rest);
        }
        if (rest) n += rest * traverse(partition,next+1,active & row[residual],choices,rest-1);
        return n;
    }

public:
    Cover(Forms const& forms, std::vector<Family> const& masks, unsigned alphabet_size)
        : sizes(alphabet_size), index(forms.index) {
        if (masks.size() > N*64) throw std::length_error("Unsupported family count");
        for (unsigned i = 0; i < masks.size(); ++i) {
            Set bit = Set{1} << (i%64);
            all.bits[i/64] |= bit;
            for (unsigned c = 0; c <= labels; ++c)
                for (Set g = masks[i][c]; g; g &= g-1) permitted[std::countr_zero(g)][c].bits[i/64] |= bit;
        }
    }

    Quantity count(Layout const& layout) const {
        unsigned k = layout.alphabet.size();
        if (sizes < k || sizes > 26) throw std::invalid_argument("Unsupported size");
        Quantity total = 0;
        Partitions(layout.old,layout.x,layout.y).each([&](auto const& p) {
            total += traverse(p,0,all,(1u << k)-1,sizes-k);
        });
        return total;
    }
};

inline Quantity union_count(Layout const& layout, Forms const& forms,
                            std::vector<Family> const& rules, unsigned alphabet_size = 26) {
    if (rules.size() <= 64) return Cover<1>(forms,rules,alphabet_size).count(layout);
    if (rules.size() <= 256) return Cover<4>(forms,rules,alphabet_size).count(layout);
    if (rules.size() <= 1024) return Cover<16>(forms,rules,alphabet_size).count(layout);
    if (rules.size() <= 4096) return Cover<64>(forms,rules,alphabet_size).count(layout);
    if (rules.size() <= 8192) return std::make_unique<Cover<128>>(forms,rules,alphabet_size)->count(layout);
    if (rules.size() <= 16384) return std::make_unique<Cover<256>>(forms,rules,alphabet_size)->count(layout);
    if (rules.size() <= 32768) return std::make_unique<Cover<512>>(forms,rules,alphabet_size)->count(layout);
    throw std::length_error("Too many distinct placement conditions");
}
}
