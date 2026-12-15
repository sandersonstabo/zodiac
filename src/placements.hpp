#pragma once

#include "clues.hpp"

#include <unordered_map>
#include <unordered_set>

namespace placements {
using Key = uint32_t;

inline Key encode(std::string_view letters) {
    Key code = 0;
    if (letters.size() != 5) throw std::invalid_argument("Invalid shared key size");
    for (char c : letters) {
        if (!uppercase(c)) throw std::invalid_argument("Invalid shared key letter");
        code = code * 26 + (c - 'A');
    }
    return code;
}

struct Index {
    std::unordered_map<Key, unsigned> frequency;
    std::vector<coupling::Evidence> near;

    Index(std::string const& signs, history::Strings const& words) {
        clues::Pool pool(signs, words);
        for (auto const& word : pool.exact) ++frequency[encode(history::signature(signs, word))];
        for (auto const& row : pool.eligible[1]) near.push_back(row.evidence);
    }

    unsigned count(Key code) const {
        auto it = frequency.find(code);
        return it == frequency.end() ? 0 : it->second;
    }
};

struct Alignment {
    std::string text;
    int gap{-1};
};

struct Column {
    std::string word;
    int local;
    std::vector<Alignment> options;
};

inline std::vector<Column> candidates(std::string const& y, history::Strings const& words) {
    auto duplicates = Repeats(y);
    std::vector<Column> result;
    for (auto const& text : words) {
        if (text.size() == y.size()) {
            int cost = duplicates.changes(text);
            if (cost <= 1) result.push_back({text, cost, {{text}}});
            continue;
        }
        Column candidate{text, 1, {}};
        if (text.size() + 1 == y.size()) {
            for (size_t i = 0; i < y.size(); ++i) {
                auto joined = text.substr(0, i) + char(0) + text.substr(i);
                if (!duplicates.changes(joined)) candidate.options.push_back({joined, static_cast<int>(i)});
            }
        } else if (text.size() == y.size() + 1) {
            for (size_t i = 0; i < text.size(); ++i) {
                auto joined = history::omit(text, i);
                if (!duplicates.changes(joined)) candidate.options.push_back({joined});
            }
        } else throw std::invalid_argument("Unsupported proposal length");
        if (!candidate.options.empty()) result.push_back(std::move(candidate));
    }
    return result;
}

struct Placement {
    std::array<int, 5> columns;

    Placement(std::string_view signs, std::string_view labels) {
        if (labels.size() != 5) throw std::invalid_argument("Need five labels");
        for (size_t i = 0; i < 5; ++i) {
            if (std::ranges::count(labels, labels[i]) != 1 || std::ranges::count(signs, labels[i]) != 1)
                throw std::invalid_argument("Labels must name distinct singletons");
            columns[i] = static_cast<int>(signs.find(labels[i]));
        }
    }

    std::string signature(Alignment const& option) const {
        std::string value;
        for (int i : columns) value += option.text.at(i);
        return value;
    }
};

struct Stat {
    uint64_t perfect{};
    uint64_t near{};
    uint64_t hook{};
    uint64_t crosshair{};
    uint64_t different_keys{};

    std::array<uint64_t, 5> measures() const {
        return {perfect, near, hook, crosshair, different_keys};
    }
};

inline Stat score(Placement const& p, Index const& index, std::vector<Column> const& words) {
    Stat result;
    std::unordered_set<Key> keys;
    for (auto const& proposal : words) {
        std::unordered_set<Key> seen;
        auto visit = [&](std::string_view value, int gap) {
            Key key = encode(value);
            if (auto n = index.count(key)) {
                if (seen.insert(key).second) result.near += n;
                keys.insert(key);
                if (gap == p.columns[3]) result.hook += n;
                if (gap == p.columns[4]) result.crosshair += n;
            }
        };
        for (auto const& option : proposal.options) {
            auto value = p.signature(option);
            auto hole = value.find('\0');
            if (!proposal.local) {
                result.perfect += index.count(encode(value));
                for (auto const& item : index.near) {
                    bool matches = false;
                    for (auto const& aligned : item.offsets) {
                        if (aligned.cost != 1) continue;
                        bool possible = true;
                        for (size_t i = 0; i < 5; ++i)
                            possible &= (aligned.allowed[i] & (1U << (value[i] - 'A'))) != 0;
                        matches |= possible;
                    }
                    if (matches) ++result.near;
                }
                auto intact = value;
                for (size_t i = 0; i < 5; ++i) {
                    for (char c = 'A'; c <= 'Z'; ++c) {
                        value[i] = c;
                        visit(value, -1);
                    }
                    value[i] = intact[i];
                }
            } else if (hole == std::string::npos) {
                visit(value, option.gap);
            } else {
                for (char c = 'A'; c <= 'Z'; ++c) {
                    value[hole] = c;
                    visit(value, option.gap);
                }
            }
        }
    }
    result.different_keys = keys.size();
    return result;
}

inline history::Catalog alternatives(std::string const& signs) {
    history::Catalog result;
    auto& fixed = result["fixed_E"];
    auto& all = result["capitals"];
    for (auto const& labels : history::placements(signs)) {
        all.insert(labels);
        if (labels[1] == 'E') fixed.insert(labels);
    }
    for (auto const& labels : history::permutations()) result["permute"].insert(labels);
    for (char c : signs) {
        if (std::ranges::count(signs, c) != 1 || std::string_view("AEM[").find(c) != std::string_view::npos) continue;
        result["move_z"].insert(std::string("AEM[") + c);
    }
    return result;
}

inline history::Strings strip(history::Strings const& texts, size_t length, size_t pos) {
    history::Strings forms;
    for (auto const& t : texts)
        if (t.size() + 1 == length) forms.insert(t.substr(0, pos) + '.' + t.substr(pos));
    return forms;
}
}
