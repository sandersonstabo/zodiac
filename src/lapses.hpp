#pragma once

#include "reading.hpp"

#include <bit>
#include <cstdint>
#include <limits>
#include <optional>

namespace lapses {
using Alphabet = std::array<std::string,26>;
constexpr unsigned unreachable = std::numeric_limits<unsigned>::max();

struct Optimum {
    unsigned cost{unreachable};
    uint64_t count{};
    std::string order;

    void include(Optimum const& prefix, char sign, unsigned extra) {
        auto next = prefix.cost+extra;
        if (next < cost) {
            cost = next;
            count = 0;
            order = prefix.order+sign;
        }
        if (next == cost) count += prefix.count;
    }
};

inline std::optional<Optimum> cycle(std::string_view group, std::string_view stream) {
    if (group.empty() && !stream.empty()) return std::nullopt;
    auto m = group.size();
    if (m > 16) throw std::invalid_argument("Oversized group");
    std::vector<unsigned> mismatch(m*m);
    for (size_t i = 0; i < stream.size(); ++i) {
        if (!stream[i]) continue;
        for (size_t j = 0; j < m; ++j) mismatch[(i%m)*m+j] += stream[i] != group[j];
    }
    std::vector<Optimum> options(1u<<m);
    options[0] = {0,1,{}};
    for (size_t used = 0; used < options.size(); ++used) {
        size_t level = std::popcount(used);
        for (size_t j = 0; j < m; ++j) {
            auto bit = 1u<<j;
            if (!(used&bit)) options[used|bit].include(options[used],group[j],mismatch[level*m+j]);
        }
    }
    return options.back();
}

inline Alphabet groups(std::string const& code) {
    auto key = Solution(code);
    Alphabet result;
    for (int i = '!'; i <= '~'; ++i)
        if (auto v = key.assignment(i)) result[v-'A'] += static_cast<char>(i);
    return result;
}

struct Item {
    size_t reading, grid;
    char sign, raw, proposed;
    unsigned choice{};
};

struct Trial {
    Alphabet key;
    std::vector<Item> letters;
    std::vector<Item> edits;
    std::array<bool,26> affected{};

    Trial(Alphabet symbols, std::vector<Item> input, bool printed)
        : key(std::move(symbols)), letters(std::move(input)) {
        for (auto& v : letters) {
            if (v.raw == v.proposed) continue;
            if (edits.size() >= 24) throw std::invalid_argument("Too many ambiguous positions");
            affected.at(v.raw-'A') = affected.at(v.proposed-'A') = true;
            v.choice = 1u<<edits.size();
            edits.push_back(v);
        }
        if (printed) std::ranges::sort(letters,{},&Item::grid);
    }

    Alphabet sequences(unsigned mask) const {
        Alphabet result;
        for (auto const& v : letters) {
            if (v.choice&mask) result[v.proposed-'A'] += '\0';
            else result[v.raw-'A'] += v.sign;
        }
        return result;
    }

    std::string decision(unsigned mask) const {
        std::string result;
        for (auto const& e : edits) result += (e.choice&mask) ? '1' : '0';
        return result;
    }
};

inline Trial section(std::string const& code, size_t start, size_t end, bool printed) {
    auto order = reading_order(code);
    if (start >= end || end > order.size()) throw std::invalid_argument("Bad section");
    auto fragment = read_solution(code).window(0,order.size());
    std::vector<Item> rows;
    for (size_t i = 0; i < order.size(); ++i)
        if (order[i] >= start && order[i] < end)
            rows.push_back({i,order[i],fragment.cipher[i],fragment.literal[i],fragment.aligned[i]});
    return Trial(groups(code),std::move(rows),printed);
}

struct Score {
    unsigned total{}, changed{};
    std::array<Optimum,26> letters;
};

inline std::optional<Score> evaluate(Trial const& t, unsigned mask) {
    auto words = t.sequences(mask);
    Score result;
    for (size_t j = 0; j < words.size(); ++j) {
        auto opt = cycle(t.key[j],words[j]);
        if (!opt) return std::nullopt;
        result.letters[j] = *opt;
        result.total += opt->cost;
        if (t.affected[j]) result.changed += opt->cost;
    }
    return result;
}

inline uint64_t combinations(unsigned n, unsigned k) {
    if (n < k) return 0;
    uint64_t out = 1;
    for (unsigned i = 0; i < std::min(k,n-k); ++i) {
        if (out > std::numeric_limits<uint64_t>::max()/(n-i)) throw std::overflow_error("Combination too large");
        out = out*(n-i)/(i+1);
    }
    return out;
}

struct Population {
    std::string stream, selected;

    uint64_t choices() const {
        return combinations(stream.size(),selected.size());
    }

    uint64_t together() const {
        if (selected.empty()) return 1;
        std::array<unsigned,128> counts{};
        for (unsigned char c : stream) ++counts.at(c);
        uint64_t sum = 0;
        for (auto n : counts) sum += combinations(n,selected.size());
        return sum;
    }
};

inline Population population(Trial const& t, char raw, std::optional<size_t> ignore = std::nullopt) {
    Population result;
    for (auto const& v : t.letters) {
        if (v.raw != raw || ignore == v.reading) continue;
        result.stream += v.sign;
        if (v.choice) result.selected += v.sign;
    }
    return result;
}
}
