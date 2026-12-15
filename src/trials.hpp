#pragma once

#include "language.hpp"
#include "reading.hpp"
#include "slips.hpp"

#include <optional>
#include <random>
#include <unordered_set>

namespace trials {
using Positions = std::array<std::vector<int>, 26>;

template<class T>
inline void mix(std::vector<T>& values, std::mt19937_64& random) {
    for (auto i = values.size(); i > 1; --i) std::swap(values[i - 1], values[random() % i]);
}

inline Positions positions(std::string_view plain, std::mt19937_64& random) {
    Positions occurrences;
    for (size_t i = 0; i < plain.size(); ++i)
        occurrences.at(plain[i] - 'A').push_back(static_cast<int>(i));
    for (auto& items : occurrences) mix(items, random);
    return occurrences;
}

inline void assign(std::string& code, std::vector<int>& pool, char sign, int count) {
    for (int i = 0; i < count; ++i) {
        code[pool.back()] = sign;
        pool.pop_back();
    }
}

inline bool complete(std::string& code, Positions& pool, std::string_view pairs,
                     std::string_view singles, std::mt19937_64& random) {
    std::vector<int> choices;
    for (int i = 0; i < 26; ++i)
        for (size_t j = 1; j < pool[i].size(); j += 2) choices.push_back(i);
    if (choices.size() < pairs.size()) return false;
    mix(choices, random);
    for (size_t i = 0; i < pairs.size(); ++i) assign(code, pool[choices[i]], pairs[i], 2);
    choices.clear();
    for (auto const& indices : pool) choices.insert(choices.end(), indices.begin(), indices.end());
    if (choices.size() != singles.size()) throw std::invalid_argument("Wrong profile size");
    mix(choices, random);
    for (size_t i = 0; i < choices.size(); ++i) code[choices[i]] = singles[i];
    return true;
}

inline std::optional<std::string> plant(std::string_view plain, std::mt19937_64& random,
                                        std::string_view shared = {}) {
    auto pool = positions(plain, random);
    std::string result(plain.size(), ' ');
    if (plain.size() == 13) {
        std::vector<int> triples;
        for (int i = 0; i < 26; ++i)
            if (pool[i].size() >= 3) triples.push_back(i);
        mix(triples, random);
        for (auto index : triples) {
            auto available = pool;
            assign(result, available[index], '0', 3);
            if (complete(result, available, "ANM", "EzK[", random)) return result;
            result.assign(plain.size(), ' ');
        }
    } else if (plain.size() == 32) {
        std::string_view common = "AEM[z";
        std::string_view singles = "J|#kf8?RTGX6FDVj%HLPW";
        if (shared.empty()) {
            if (complete(result, pool, "C9O", std::string(common) + std::string(singles), random)) return result;
        } else {
            if (shared.size() != common.size()) throw std::invalid_argument("Incomplete signature");
            for (size_t i = 0; i < shared.size(); ++i) {
                auto& choices = pool.at(shared[i] - 'A');
                if (choices.empty()) return {};
                assign(result, choices, common[i], 1);
            }
            if (complete(result, pool, "C9O", singles, random)) return result;
        }
    } else {
        throw std::invalid_argument("Unsupported length");
    }
    return {};
}

inline std::string signature(std::string_view code, std::string_view plain) {
    std::string value;
    for (char c : std::string_view("AEM[z")) value += plain.at(code.find(c));
    return value;
}

inline std::vector<std::string> sample(language::Documents const& docs, size_t length, size_t limit, uint64_t seed) {
    std::mt19937_64 random(seed + length);
    std::vector<std::pair<int, int>> offsets;
    for (size_t i = 0; i < docs.size(); ++i)
        for (size_t j = 0; j + length <= docs[i].size(); ++j) offsets.emplace_back(i, j);
    if (limit) mix(offsets, random);
    std::vector<std::string> samples;
    std::unordered_set<std::string> seen;
    for (auto [index, start] : offsets) {
        std::string word = docs[index].substr(start, length);
        if (!seen.insert(word).second) continue;
        samples.push_back(std::move(word));
        if (samples.size() == limit) break;
    }
    return samples;
}

struct Candidate {
    std::string guess;
    language::Scores scores;
};

inline std::vector<Candidate> choices(language::Documents const& docs, language::Mixture const& mixture,
                                      size_t width, size_t limit) {
    std::vector<Candidate> pool;
    for (auto w : {width, width - 1, width + 1}) {
        auto alternatives = sample(docs, w, limit, 4083401332ULL);
        for (auto const& guess : alternatives) pool.push_back({guess, mixture.score(guess, width)});
    }
    return pool;
}
}
