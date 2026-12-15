#pragma once

#include "routes.hpp"

#include <array>
#include <bit>
#include <cstdint>
#include <optional>
#include <unordered_map>

namespace shape {
using PatternId = uint64_t;
using Groups = std::array<unsigned, 4>;

inline PatternId encode(Groups groups) {
    if (groups[1] > groups[2]) std::swap(groups[1], groups[2]);
    if (groups[2] > groups[3]) std::swap(groups[2], groups[3]);
    if (groups[1] > groups[2]) std::swap(groups[1], groups[2]);
    return groups[0] | (PatternId(groups[1]) << 13) | (PatternId(groups[2]) << 26) | (PatternId(groups[3]) << 39);
}

inline Groups decode(PatternId id) {
    Groups groups;
    for (auto& g : groups) {
        g = id & 8191;
        id >>= 13;
    }
    return groups;
}

inline std::optional<PatternId> profile(std::string_view text) {
    if (text.size() != 13) return {};
    std::array<unsigned, 128> occurrences{};
    for (unsigned i = 0; i < 13; ++i) occurrences.at(text[i]) |= 1U << i;
    Groups groups{};
    int next = 1;
    for (unsigned mask : occurrences) {
        auto size = std::popcount(mask);
        if (size <= 1) continue;
        if (size == 2 && next < 4) groups[next++] = mask;
        else if (size == 3 && !groups[0]) groups[0] = mask;
        else return {};
    }
    if (!groups[0] || next != 4) return {};
    return encode(groups);
}

enum class Move { Adjacent, Any };

inline PatternId swap(Groups groups, int a, int b) {
    auto mask = (1U << a) | (1U << b);
    for (auto& g : groups)
        if (((g >> a) ^ (g >> b)) & 1U) g ^= mask;
    return encode(groups);
}

struct Hash {
    size_t operator()(PatternId id) const {
        id = (id ^ (id >> 30)) * 0xbf58476d1ce4e5b9ULL;
        id = (id ^ (id >> 27)) * 0x94d049bb133111ebULL;
        return id ^ (id >> 31);
    }
};

class Distances {
    std::unordered_map<PatternId, int, Hash> depth;
public:
    std::vector<size_t> counts;

    Distances(std::vector<PatternId> const& starts, Move move) {
        depth.reserve(900900);
        std::vector<PatternId> todo;
        todo.reserve(900900);
        for (auto id : starts)
            if (depth.emplace(id, 0).second) todo.push_back(id);
        size_t lo = 0;
        while (lo < todo.size()) {
            size_t end = todo.size();
            counts.push_back(end - lo);
            for (; lo < end; ++lo) {
                auto id = todo[lo];
                auto groups = decode(id);
                for (int i = 0; i < 12; ++i) {
                    int limit = move == Move::Adjacent ? i + 2 : 13;
                    for (int j = i + 1; j < limit; ++j) {
                        auto next = swap(groups, i, j);
                        if (next != id && depth.try_emplace(next, counts.size()).second)
                            todo.push_back(next);
                    }
                }
            }
        }
    }

    int distance(PatternId pattern) const { return depth.at(pattern); }
    size_t size() const { return depth.size(); }
};

inline std::vector<std::string> assignments(std::string_view signs, std::string_view target) {
    if (!profile(signs) || !profile(target)) throw std::invalid_argument("Unexpected profile");
    auto by_count = [](std::string_view text, int frequency) {
        std::string result;
        for (auto c : text)
            if (std::ranges::count(text, c) == frequency && result.find(c) == std::string::npos) result += c;
        std::ranges::sort(result);
        return result;
    };
    auto alphabet = by_count(signs, 3) + by_count(signs, 2) + by_count(signs, 1);
    auto triple = by_count(target, 3), pairs = by_count(target, 2), singles = by_count(target, 1);
    std::vector<std::string> result;
    do {
        do {
            auto key = triple + pairs + singles;
            std::string candidate;
            for (auto c : signs) candidate += key[alphabet.find(c)];
            result.push_back(candidate);
        } while (std::next_permutation(singles.begin(), singles.end()));
    } while (std::next_permutation(pairs.begin(), pairs.end()));
    return result;
}

inline int adjacent(std::string word, std::string_view target) {
    int result = 0;
    if (word.size() != target.size()) throw std::invalid_argument("Length mismatch");
    for (size_t i = 0; i < target.size(); ++i) {
        auto j = word.find(target[i], i);
        if (j == std::string::npos) throw std::invalid_argument("Different frequencies");
        result += static_cast<int>(j - i);
        std::rotate(word.begin() + i, word.begin() + j, word.begin() + j + 1);
    }
    return result;
}

inline int arbitrary(std::string word, std::string_view target) {
    if (word == target) return 0;
    auto mismatch = std::mismatch(word.begin(), word.end(), target.begin(), target.end());
    size_t i = mismatch.first - word.begin();
    int best = 1000;
    for (size_t j = i + 1; j < word.size(); ++j) {
        if (word[j] != target[i] || word[j] == target[j]) continue;
        std::swap(word[i], word[j]);
        best = std::min(best, 1 + arbitrary(word, target));
        std::swap(word[i], word[j]);
    }
    return best;
}
}
