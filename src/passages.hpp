#pragma once

#include "coupling.hpp"
#include "routes.hpp"

#include <map>
#include <set>

namespace passages {
struct Text {
    std::string name;
    std::string letters;
    std::vector<uint8_t> boundary{1};

    Text(std::string title, std::string_view input) : name(std::move(title)) {
        for (char c : input) {
            if (c == ' ') {
                boundary.back() = 1;
            } else {
                if (!uppercase(c)) throw std::invalid_argument("Normalize text into uppercase words");
                letters += c;
                boundary.push_back(0);
            }
        }
        if (letters.empty() || name.empty()) throw std::invalid_argument("Empty source");
        boundary.back() = 1;
    }

    bool whole(size_t start, size_t length) const {
        return boundary.at(start) && boundary.at(start + length);
    }
};

inline std::vector<Text> load(std::string const& file) {
    std::vector<Text> texts;
    std::string row;
    std::ifstream source(file);
    std::set<std::string> seen;
    while (std::getline(source, row)) {
        if (!row.empty() && row.back() == '\r') row.pop_back();
        auto split = row.find('\t');
        if (split == std::string::npos) throw std::invalid_argument("Need a title and text");
        auto name = row.substr(0, split);
        if (!seen.insert(name).second) throw std::invalid_argument("Duplicate title");
        texts.emplace_back(name, std::string_view(row).substr(split + 1));
    }
    if (!source.eof() || texts.empty()) throw std::runtime_error("Missing input");
    return texts;
}

struct Span {
    size_t document;
    size_t start;
    size_t size;
    bool whole;
    bool overlaps(Span const& other) const {
        return document == other.document && start < other.start + other.size && other.start < start + size;
    }
};

struct Window {
    Span region;
    coupling::Evidence links;
};

using Tally = std::array<size_t, 4>;
using Profile = std::map<std::tuple<size_t, size_t, bool>, Tally>;

struct Pool {
    Profile profile;
    std::array<std::vector<Window>, 3> eligible;
};

inline Pool scan(std::vector<Text> const& texts, std::string_view cipher, bool words_only = false) {
    coupling::Layout layout(cipher);
    Pool results;
    for (size_t i = 0; i < texts.size(); ++i) {
        auto const& text = texts[i];
        std::string_view letters(text.letters);
        size_t width = cipher.size();
        for (size_t n = width - 1; n <= width + 1; ++n) {
            auto& partial = results.profile[{i, n, false}];
            auto& words = results.profile[{i, n, true}];
            for (size_t j = 0; j + n <= letters.size(); ++j) {
                bool whole = text.whole(j, n);
                if (words_only && !whole) continue;
                auto fit = layout.read(letters.substr(j, n));
                ++(whole ? words : partial)[fit.minimum];
                if (fit.minimum < 3)
                    results.eligible[fit.minimum].push_back({{i, j, n, whole}, std::move(fit)});
            }
        }
    }
    return results;
}

struct Hit {
    Span left;
    Span right;
    int local;
    int total;
};

inline std::vector<Hit> link(Pool const& short_pool, Pool const& long_pool) {
    std::vector<Hit> output;
    for (size_t i = 0; i < 3; ++i) {
        for (size_t j = 0; i + j < 3; ++j) {
            for (auto const& left : short_pool.eligible[i]) {
                for (auto const& right : long_pool.eligible[j]) {
                    if (left.region.overlaps(right.region)) continue;
                    auto cost = coupling::distance(left.links, right.links);
                    if (cost < 3)
                        output.push_back({left.region, right.region, static_cast<int>(i + j), cost});
                }
            }
        }
    }
    return output;
}
}
