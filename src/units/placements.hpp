#pragma once

#include "../rotation.hpp"
#include <optional>

namespace units {
constexpr unsigned capacity = 210;
constexpr unsigned labels = 9;
constexpr unsigned residual = labels;
constexpr unsigned limit = 8;

struct Positions {
    std::array<uint64_t,4> words{};
    void set(unsigned i) { words.at(i/64) |= uint64_t{1} << (i%64); }

    bool has(unsigned i) const { return words.at(i/64) & (uint64_t{1} << (i%64)); }

    unsigned count() const {
        unsigned n = 0;
        for (uint64_t word : words) n += std::popcount(word);
        return n;
    }

    template<class F>
    void each(F visit) const {
        for (unsigned i = 0; i < words.size(); ++i)
            for (uint64_t v = words[i]; v; v &= v-1) visit(64*i + std::countr_zero(v));
    }

    Positions& operator&=(Positions const& right) {
        for (unsigned i = 0; i < words.size(); ++i) words[i] &= right.words[i];
        return *this;
    }

    bool operator==(Positions const&) const = default;
};

struct Support {
    std::array<Positions,2> orders{};

    Support operator&(Support const& other) const {
        Support both = *this;
        for (unsigned i = 0; i < orders.size(); ++i) both.orders[i] &= other.orders[i];
        return both;
    }

    bool empty() const {
        uint64_t any = 0;
        for (auto const& order : orders) for (auto word : order.words) any |= word;
        return !any;
    }

    bool operator==(Support const&) const = default;
};

struct Placement {
    unsigned first, second;
    std::string text;
};

inline std::vector<Placement> align_masks(unsigned length, std::string const& a, std::string const& b) {
    if (a.empty() || b.empty() || length < a.size()+b.size() || length > 32 ||
        length-a.size()-b.size() > 20 ||
        !std::ranges::all_of(a+b,[](char c) { return c=='.' || uppercase(c); }))
        throw std::invalid_argument("Unsupported pair of anchors");
    std::vector<Placement> rows;
    for (unsigned i = 0; i+a.size()+b.size() <= length; ++i) {
        for (unsigned j = i+a.size(); j+b.size() <= length; ++j) {
            std::string mask(length,'.');
            mask.replace(i,a.size(),a);
            mask.replace(j,b.size(),b);
            rows.push_back(Placement{i,j,mask});
        }
    }
    return rows;
}

inline std::vector<Placement> arrange(unsigned length, std::string const& a, std::string const& b) {
    if (!std::ranges::all_of(a+b,uppercase)) throw std::invalid_argument("Unexpected unit letters");
    auto rows = align_masks(length,a,b);
    if (rows.size() > capacity) throw std::invalid_argument("Too many positions");
    return rows;
}

struct Observations {
    std::array<unsigned,labels> fixed{};
    std::array<std::string,labels> extra{};
    unsigned locked{};
    bool accepts = true;
};

struct Layout {
    std::string x, y, old, alphabet;
    std::array<std::vector<Placement>,2> positions;

    Layout(std::string_view first, std::string_view second, std::string const& a, std::string const& b)
        : x(first), y(second), old(Pattern(first).distinct), alphabet(Pattern(a+b).distinct),
          positions{arrange(y.size(),a,b), arrange(y.size(),b,a)} {
        if (old.size() > limit || alphabet.size() > labels || old.size()+alphabet.size()+1 > 26)
            throw std::invalid_argument("Unsupported dimensions");
        auto fresh = Pattern(y).distinct;
        auto repeat = std::ranges::count_if(fresh,[&](char c) {
            return old.find(c) == old.npos && std::ranges::count(y,c) > 1;
        });
        if (old.size()+alphabet.size()+repeat+1 > 26)
            throw std::invalid_argument("Cannot guarantee a completion for unused signs");
    }

    Observations read(Placement const& p) const {
        Observations obs;
        std::array<char,128> assigned{};
        for (unsigned i = 0; i < y.size(); ++i) {
            char c = p.text.at(i);
            if (c == '.') continue;
            auto& assignment = assigned.at(static_cast<unsigned char>(y[i]));
            if (assignment) {
                if (assignment != c) obs.accepts = false;
                continue;
            }
            assignment = c;
            auto u = alphabet.find(c);
            auto j = old.find(y[i]);
            if (j == old.npos) obs.extra.at(u) += y[i];
            else {
                obs.fixed.at(u) |= 1u << j;
                obs.locked |= 1u << j;
            }
        }
        return obs;
    }
};

using Choices = std::array<Support,labels+1>;

struct Tables {
    Layout layout;
    Support direct, rotation;
    std::array<Choices,limit> singles{};
    std::vector<Choices> groups;

    explicit Tables(Layout value) : layout(std::move(value)), groups(1u << layout.old.size()) {
        for (unsigned order = 0; order < 2; ++order) {
            auto const& items = layout.positions[order];
            for (unsigned p = 0; p < items.size(); ++p) build(order,p,layout.read(items[p]));
        }
    }

    void build(unsigned order, unsigned p, Observations const& obs) {
        if (!obs.accepts) return;
        direct.orders[order].set(p);
        for (unsigned j = 0; j < layout.old.size(); ++j) {
            unsigned fixed = obs.locked & (1u << j);
            if (!fixed) singles[j][residual].orders[order].set(p);
            for (unsigned u = 0; u < layout.alphabet.size(); ++u) {
                if (!fixed || (obs.fixed[u] & fixed)) singles[j][u].orders[order].set(p);
            }
        }
        auto valid = [&](std::string const& signs) { return rotations_fit(signs,layout.x,layout.y); };
        for (auto const& letters : obs.extra) if (!valid(letters)) return;
        rotation.orders[order].set(p);
        for (unsigned g = 1; g < groups.size(); ++g) {
            auto signs = subset(layout.old,g);
            if (!valid(signs)) continue;
            if (!(g & obs.locked)) groups[g][residual].orders[order].set(p);
            for (unsigned u = 0; u < layout.alphabet.size(); ++u) {
                if ((g & obs.locked) != obs.fixed[u]) continue;
                if (valid(signs + obs.extra[u])) groups[g][u].orders[order].set(p);
            }
        }
    }

    unsigned category(char c) const {
        auto i = layout.alphabet.find(c);
        return i == layout.alphabet.npos ? residual : static_cast<unsigned>(i);
    }

    std::pair<Support,Support> evaluate(std::string const& reading) const {
        if (!Pattern(layout.x).matches(reading) || !std::ranges::all_of(reading,uppercase))
            throw std::invalid_argument("Not a simple substitution");
        auto unlocked = direct, cycles = rotation;
        std::array<unsigned,26> masks{};
        for (unsigned j = 0; j < layout.old.size(); ++j) {
            char c = reading[layout.x.find(layout.old[j])];
            unlocked = unlocked & singles[j][category(c)];
            masks[c-'A'] |= 1u << j;
        }
        for (unsigned i = 0; i < 26; ++i)
            if (masks[i]) cycles = cycles & groups[masks[i]][category('A'+i)];
        return {unlocked,cycles};
    }
};

inline Layout actual() {
    return Layout(read_pattern("z13").symbols,read_pattern("z32").symbols,"RADIANS","INCHES");
}
}
