#pragma once

#include "history.hpp"

namespace clues {
using history::Strings;
inline constexpr std::array numbers{"ZERO", "ONE", "TWO", "THREE", "FOUR", "FIVE", "SIX",
                                    "SEVEN", "EIGHT", "NINE", "TEN", "ELEVEN", "TWELVE"};
inline constexpr std::array prefixes{"", "AT", "IN", "IS", "ITIS", "ITS", "JUST", "ABOUT", "USE", "TRY",
                                    "ASSUME", "ESTIMATE", "EXACTLY", "MEASURE"};

inline Strings quantities(std::string const& singular, std::string const& plural, std::string const& article) {
    Strings words;
    for (size_t i = 0; i < numbers.size(); ++i) {
        std::string n = numbers[i];
        words.insert(n + (i == 1 ? singular : plural));
        if (i) {
            for (auto extra : {"ANDAHALF", "ANDONEHALF", "ANDAQUARTER", "ANDONEQUARTER", "ANDTHREEQUARTERS"})
                words.insert(n + extra + plural);
        }
        for (size_t j = 0; j < 10; ++j) words.insert(n + "POINT" + numbers[j] + plural);
    }
    for (std::string prefix : {"", "HALF", "AQUARTEROF", "ONEQUARTEROF", "THREEQUARTERSOF"})
        words.insert(prefix + article + singular);
    words.insert("ONEHALF" + singular);
    return words;
}

inline Strings phrases(Strings const& left, Strings const& right, bool bare) {
    Strings result;
    for (std::string start : prefixes) {
        if (bare && !start.empty()) continue;
        for (auto const& a : left) {
            for (auto join : {"", "AND", "PLUS", "BY"}) {
                auto first = start + a + join;
                for (auto const& b : right) {
                    auto n = first.size() + b.size();
                    if (n >= 31 && n <= 33) result.insert(first + b);
                }
            }
        }
    }
    return result;
}

inline std::map<std::string, Strings> language() {
    auto a = quantities("RADIAN", "RADIANS", "A");
    auto b = quantities("INCH", "INCHES", "AN");
    return {{"bare", phrases(a, b, true)}, {"order", phrases(a, b, false)}, {"reverse", phrases(b, a, false)}};
}

inline Strings suffix(std::string const& ending, bool flexible) {
    if (ending.empty() || ending.size() > 31) throw std::invalid_argument("Bad suffix");
    Strings masks;
    for (size_t n : {31, 32, 33}) {
        if (!flexible && n != 32) continue;
        masks.insert(std::string(n - ending.size(), '.') + ending);
    }
    return masks;
}

inline Strings anchors(std::string const& a, std::string const& b, bool at_end) {
    if (a.empty() || b.empty()) throw std::invalid_argument("Empty anchor");
    Strings masks;
    for (size_t j = 0; j + b.size() <= 32; ++j) {
        if (at_end && j + b.size() != 32) continue;
        for (size_t i = 0; i + a.size() <= j; ++i) {
            auto text = std::string(32, '.');
            text.replace(i, a.size(), a);
            text.replace(j, b.size(), b);
            masks.insert(text);
        }
    }
    return masks;
}

struct Candidate {
    std::string label;
    coupling::Evidence evidence;
};

struct Pool {
    std::array<std::vector<Candidate>, 3> eligible;
    history::Counts local{};
    Strings exact;

    Pool(std::string const& signs, Strings const& words) {
        coupling::Layout layout(signs);
        for (auto const& word : words) {
            auto e = layout.partial(word);
            ++local[e.minimum];
            if (e.minimum == 0) exact.insert(word);
            if (e.minimum < 3) eligible[e.minimum].push_back({word, std::move(e)});
        }
    }
};

struct Pairing {
    history::Counts pairs{};
    history::Counts left{};
    history::Counts right{};

    Pairing(Pool const& a, Pool const& b) {
        std::array<std::vector<int>, 3> best_left, best_right;
        for (int i = 0; i < 3; ++i) {
            best_left[i].resize(a.eligible[i].size(), 3);
            best_right[i].resize(b.eligible[i].size(), 3);
        }
        uint64_t n = std::accumulate(a.local.begin(), a.local.end(), uint64_t{});
        uint64_t m = std::accumulate(b.local.begin(), b.local.end(), uint64_t{});
        for (int i = 0; i < 3; ++i) {
            for (int j = 0; i + j < 3; ++j) {
                for (size_t k = 0; k < b.eligible[j].size(); ++k) {
                    auto const& rhs = b.eligible[j][k].evidence;
                    for (size_t h = 0; h < a.eligible[i].size(); ++h) {
                        auto const& lhs = a.eligible[i][h].evidence;
                        int d = coupling::distance(lhs, rhs);
                        if (d >= 3) continue;
                        ++pairs[d];
                        best_left[i][h] = std::min(best_left[i][h], d);
                        best_right[j][k] = std::min(best_right[j][k], d);
                    }
                }
            }
        }
        for (auto const& scores : best_left)
            for (int d : scores) ++left[d];
        for (auto const& scores : best_right)
            for (int d : scores) ++right[d];
        auto finish = [](history::Counts& counts, uint64_t total) {
            counts[3] = total - counts[0] - counts[1] - counts[2];
        };
        finish(left, n);
        finish(right, m);
        finish(pairs, n * m);
    }
};
}
