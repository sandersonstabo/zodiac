#pragma once

#include "factors.hpp"
#include "logs.hpp"
#include "planted.hpp"
#include "routes.hpp"

namespace reuse {
using Key = std::array<char, 128>;
using Score = factors::Profile;

struct Messages {
    std::string x;
    std::string y;

    static Messages printed() {
        return {read_pattern("z13").symbols, read_pattern("z32").symbols};
    }

    Key recover(Messages const& plain) const {
        Key key{};
        auto insert = [&](auto const& cipher, auto const& reading) {
            if (cipher.size() != reading.size()) throw std::invalid_argument("Unequal lengths");
            for (size_t i = 0; i < cipher.size(); ++i) {
                auto& value = key.at(static_cast<unsigned char>(cipher[i]));
                if ((value && value != reading[i]) || !uppercase(reading[i]))
                    throw std::invalid_argument("Inconsistent key");
                value = reading[i];
            }
        };
        insert(x, plain.x);
        insert(y, plain.y);
        return key;
    }

    Key known(Solution const& solution) const {
        Key key{};
        for (unsigned char c : x + y) key.at(c) = solution.assignment(c);
        return key;
    }

    Messages apply(Key const& key) const {
        auto read = [&](std::string raw, std::string_view variables) {
            for (char& c : raw) {
                auto letter = key.at(static_cast<unsigned char>(c));
                if (letter) c = letter;
                else {
                    auto index = variables.find(c);
                    if (index == std::string_view::npos) throw std::invalid_argument("Unexpected missing sign");
                    c = '0' + index;
                }
            }
            return raw;
        };
        return {read(x, "[0"), read(y, "[?C|")};
    }
};

inline Key permute(Messages const& messages, Key const& original, bool restricted, std::mt19937_64& rng) {
    std::map<std::pair<int, int>, std::vector<unsigned char>> groups;
    for (size_t i = 0; i < original.size(); ++i) {
        if (!original[i]) continue;
        auto counts = restricted ? std::pair<int, int>{std::ranges::count(messages.x, char(i)),
                                                       std::ranges::count(messages.y, char(i))}
                                 : std::pair<int, int>{0, 0};
        groups[counts].push_back(static_cast<unsigned char>(i));
    }
    auto changed = original;
    for (auto const& [counts, members] : groups) {
        auto order = members;
        trials::mix(order, rng);
        for (size_t i = 0; i < members.size(); ++i) changed[members[i]] = original[order[i]];
    }
    return changed;
}

struct Side {
    std::vector<routes::Order> paths;
    std::vector<std::string> labels;
    std::map<routes::Order, size_t> index;
    size_t affine;

    size_t add(routes::Order order, std::string label) {
        auto [it, fresh] = index.emplace(order, paths.size());
        if (fresh) {
            paths.push_back(std::move(order));
            labels.push_back(std::move(label));
        }
        return it->second;
    }

    explicit Side(int n) {
        for (int step = 1; step < n; ++step) {
            if (std::gcd(step, n) != 1) continue;
            for (int start = 0; start < n; ++start) {
                auto label = std::to_string(step) + "/" + std::to_string(start + 1);
                add(routes::stride(n, step, start), std::move(label));
            }
        }
        affine = paths.size();
    }

    std::vector<Score> profile(std::string const& input, language::Logs const& lookup) const {
        factors::Solver solver;
        std::vector<Score> all;
        all.reserve(paths.size());
        for (auto const& path : paths) all.push_back(solver.solve(in_order(input, path), lookup));
        return all;
    }
};

struct Winner {
    int score = factors::impossible;
    int hook = -1;
    size_t i{}, j{};

    void consider(int value, int h, size_t a, size_t b) {
        if (score < value) *this = {value, h, a, b};
    }
};

struct Result {
    Winner x, y, both;

    void add(std::vector<Score> const& left, std::vector<Score> const& right, size_t i, size_t j, int k) {
        x.consider(left[i][k], k, i, j);
        y.consider(right[j][k], k, i, j);
        both.consider(left[i][k] + right[j][k], k, i, j);
    }
};

inline constexpr std::array families{"direct", "paired", "stride"};
using Results = std::array<Result, families.size()>;

struct Search {
    Side xs{13}, ys{32};
    std::vector<std::pair<size_t, size_t>> pairs;

    Search() {
        for (auto const& route : routes::family()) {
            auto i = xs.add(route.short_side, route.name);
            auto j = ys.add(route.long_side, route.name);
            pairs.emplace_back(i, j);
        }
    }

    Results run(Messages const& messages, language::Logs const& lookup) const {
        auto a = xs.profile(messages.x, lookup), b = ys.profile(messages.y, lookup);
        Results result;
        for (int h = 0; h < 26; ++h) {
            result[0].add(a, b, 0, 0, h);
            for (auto [i, j] : pairs) result[1].add(a, b, i, j, h);
            auto best = [&](auto const& scores, size_t n) {
                size_t at = 0;
                for (size_t i = 1; i < n; ++i)
                    if (scores[at][h] < scores[i][h]) at = i;
                return at;
            };
            result[2].add(a, b, best(a, xs.affine), best(b, ys.affine), h);
        }
        return result;
    }
};

inline std::string complete(std::string masked, int hook, language::Logs const& lookup) {
    std::replace(masked.begin(), masked.end(), '0', static_cast<char>('A' + hook));
    factors::Solver solver;
    for (char code : std::string_view("123")) {
        if (masked.find(code) == std::string::npos) continue;
        std::replace(masked.begin(), masked.end(), code, '0');
        auto ranks = solver.solve(masked, lookup);
        char letter = static_cast<char>('A' + std::distance(ranks.begin(), std::max_element(ranks.begin(), ranks.end())));
        std::replace(masked.begin(), masked.end(), '0', letter);
    }
    return masked;
}
}
