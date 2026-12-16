#pragma once

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <limits>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace runs {

using Text = std::string;
using View = std::string_view;
using Size = std::uint8_t;
using Alphabet = std::array<Size, 26>;

enum class Test { Three, Four, Five };
enum class Profile { Free, Early, Late };

inline constexpr size_t index(Test t, Profile p) {
    return size_t(t) * 3 + size_t(p);
}

inline constexpr std::array names{"three", "four", "five"};
inline constexpr std::array labels{"free", "z408", "z340"};

inline size_t symbol(char c) {
    if (c < 'A' || c > 'Z') throw std::invalid_argument("Expected uppercase letter");
    return size_t(c - 'A');
}

inline size_t classes(View word) {
    if (word.empty()) throw std::invalid_argument("Empty input");
    return symbol(*std::max_element(word.begin(), word.end())) + 1;
}

struct Form {
    Text pattern;
    Test test;
    std::array<std::set<Text>, 3> sizes;

    void add(Profile p, Text values) {
        if (p == Profile::Free) values.assign(classes(pattern), '1');
        if (values.size() != classes(pattern) || values.find_first_not_of("123456789") != Text::npos)
            throw std::invalid_argument("Invalid capacity vector");
        sizes.at(size_t(p)).insert(std::move(values));
    }
};

inline std::uint64_t signature(View text) {
    if (text.size() > 15) throw std::invalid_argument("Input too long");
    std::array<int, 26> previous{};
    std::uint64_t key = std::uint64_t(text.size()) << 60;
    for (size_t j = 0; j < text.size(); ++j) {
        auto& p = previous[symbol(text[j])];
        if (p) key |= (j + 1 - p) << (4 * j);
        p = int(j + 1);
    }
    return key;
}

template <class Visit>
inline void stream(View text, size_t lo, size_t hi, Visit const& visit) {
    if (lo < 1 || hi < lo || hi > 15) throw std::invalid_argument("Invalid window range");
    std::array<int, 26> previous{};
    std::array<Size, 16> next{};
    std::uint64_t key = 0;
    size_t end = 0;
    if (text.size() > size_t(std::numeric_limits<int>::max())) throw std::length_error("Source too long");
    for (size_t i = 0; i + lo <= text.size(); ++i) {
        while (end < text.size() && end < i + hi) {
            auto& p = previous[symbol(text[end])];
            if (p > int(i)) {
                auto d = end + 1 - p;
                next[(p - 1) % 16] = Size(d);
                key |= std::uint64_t(d) << (4 * (end - i));
            }
            p = int(end + 1);
            next[end % 16] = 0;
            ++end;
        }
        for (size_t n = lo; n <= end - i; ++n) {
            auto word = (key & ((std::uint64_t(1) << (4 * n)) - 1)) | (std::uint64_t(n) << 60);
            visit(i, n, word);
        }
        auto d = next[i % 16];
        if (d) key &= ~(std::uint64_t(15) << (4 * d));
        key >>= 4;
    }
}

template <class F>
inline void neighbors(Text word, size_t symbols, F const& f) {
    for (size_t i = 0; i <= word.size(); ++i) {
        for (size_t j = 0; j < symbols; ++j) {
            char c = char('A' + j);
            if (!i || word[i - 1] != c) f(Text(word).insert(i, 1, c));
            if (i < word.size() && c != word[i]) {
                std::swap(word[i], c);
                f(word);
                std::swap(word[i], c);
            }
        }
        if (i < word.size() && (!i || word[i - 1] != word[i])) f(Text(word).erase(i, 1));
        if (i + 1 < word.size() && word[i] != word[i + 1]) {
            std::swap(word[i], word[i + 1]);
            f(word);
            std::swap(word[i], word[i + 1]);
        }
    }
}

inline std::map<Text, Size> sphere(Text const& pattern, Size radius) {
    size_t n = classes(pattern);
    if (n + radius > 26 || pattern.size() + radius > 15 || pattern.size() <= radius || radius > 2)
        throw std::invalid_argument("Unsupported edit radius");
    std::map<Text, Size> seen{{pattern, 0}};
    if (radius) neighbors(pattern, n + 1, [&](Text const& a) { seen.emplace(a, 1); });
    if (radius > 1) {
        std::vector<Text> first;
        for (auto const& [a, v] : seen) if (v == 1) first.push_back(a);
        for (auto const& a : first) neighbors(a, n + 2, [&](Text const& b) { seen.emplace(b, 2); });
    }
    return seen;
}

struct Rule {
    size_t form;
    Size distance;
    std::array<Size, 15> at{};
    explicit Rule(size_t id, Size cost, View edited) : form(id), distance(cost) {
        for (size_t i = 0; i < edited.size(); ++i) {
            size_t k = symbol(edited[i]);
            if (k < at.size()) at[k] = Size(i + 1);
        }
    }

    Text fit(Form const& f, View word, Profile p, Alphabet const& capacity) const {
        size_t n = classes(f.pattern);
        std::uint32_t used = 0;
        std::array<char, 15> keys{};
        for (size_t i = 0; i < n; ++i) {
            if (at[i]) {
                keys[i] = word[at[i] - 1];
                used |= 1u << symbol(keys[i]);
            }
        }
        for (auto const& sizes : f.sizes[size_t(p)]) {
            bool ok = true;
            auto taken = used;
            for (size_t i = 0; i < n; ++i) {
                auto size = Size(sizes[i] - '0');
                if (at[i]) {
                    if (capacity[symbol(keys[i])] != size) {
                        ok = false;
                        break;
                    }
                } else {
                    size_t j = 0;
                    while (j < 26 && ((taken & (1u << j)) || capacity[j] != size)) ++j;
                    if (j == 26) {
                        ok = false;
                        break;
                    }
                    keys[i] = char('A' + j);
                    taken |= 1u << j;
                }
            }
            if (ok) {
                Text result = f.pattern;
                for (char& c : result) c = keys[symbol(c)];
                return result;
            }
        }
        return {};
    }
};

struct Hit {
    Size distance = 3;
    Text example;
};

using Hits = std::array<Hit, 9>;

class Lookup {
    static constexpr size_t bits = 21;
    std::vector<Form> forms;
    std::array<Alphabet, 3> capacity;
    std::vector<std::uint64_t> filter;
    std::unordered_map<std::uint64_t, std::vector<Rule>> rules;

    static size_t bucket(std::uint64_t key) {
        return ((key ^ (key >> 29)) * 0x9e3779b97f4a7c15ULL) >> (64 - bits);
    }

public:
    Lookup(std::vector<Form> entries, std::array<Alphabet, 3> inventory)
        : forms(std::move(entries)), capacity(inventory), filter(size_t(1) << (bits - 6)) {
        for (size_t j = 0; j < forms.size(); ++j) {
            auto const& f = forms[j];
            for (auto const& [edited, d] : sphere(f.pattern, f.test == Test::Three ? 1 : 2)) {
                auto key = signature(edited);
                auto b = bucket(key);
                filter[b >> 6] |= std::uint64_t(1) << (b & 63);
                rules[key].emplace_back(j, d, edited);
            }
        }
        for (auto& [_, list] : rules)
            std::stable_sort(list.begin(), list.end(), [](auto const& a, auto const& b) {
                return a.distance < b.distance;
            });
    }

    bool possible(std::uint64_t key) const {
        auto b = bucket(key);
        return (filter[b >> 6] >> (b & 63)) & 1;
    }

    template <class F>
    void find(std::uint64_t key, View word, F const& visit) const {
        auto it = rules.find(key);
        if (it == rules.end()) return;
        Hits hits;
        for (auto const& rule : it->second) {
            auto const& f = forms[rule.form];
            for (auto p : {Profile::Free, Profile::Early, Profile::Late}) {
                auto& hit = hits[index(f.test, p)];
                if (hit.distance <= rule.distance) continue;
                auto sample = rule.fit(f, word, p, capacity[size_t(p)]);
                if (sample.empty()) continue;
                hit = Hit{rule.distance, std::move(sample)};
            }
        }
        for (size_t i = 0; i < hits.size(); ++i)
            if (hits[i].distance < 3)
                visit(Test(i / 3), Profile(i % 3), hits[i]);
    }
};

}
