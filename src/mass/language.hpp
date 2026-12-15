#pragma once

#include "counter.hpp"
#include "../exhaustive/search.hpp"
#include <unordered_map>

namespace mass {
inline std::string letters(std::string_view signs, Pins const& pin) {
    std::string text;
    for (char sign : signs) text += pin[sign] ? pin[sign] : '.';
    return text;
}

struct Family {
    std::string pattern;
    std::string anchors;
    std::vector<std::string> base;
    std::vector<std::string> orders;

    Family(Pattern const& x, Pins const& set, Counter const& counter)
        : pattern(letters(x.symbols,set)) {
        for (char c : pattern)
            if (c != '.' && anchors.find(c) == anchors.npos) anchors += c;
        std::string remaining;
        for (char c : x.distinct) if (!set[c]) remaining += c;
        if (remaining.size() > 4 || anchors.size() > 7)
            throw std::invalid_argument("Too many label permutations");
        auto visit = [&](auto&& self, unsigned n, Pins const& pins) -> void {
            if (n == remaining.size()) {
                if (counter.rotation(pins) != 0) base.push_back(letters(x.symbols,pins));
                return;
            }
            for (char letter = 'A'; letter <= 'Z'; ++letter) {
                Pins next = pins;
                next.bind(remaining[n],letter);
                self(self,n+1,next);
            }
        };
        visit(visit,0,set);
        if (base.empty()) throw std::invalid_argument("No legal readings");
        auto order = anchors;
        std::ranges::sort(order);
        do { orders.push_back(order); } while (std::ranges::next_permutation(order).found);
    }

    std::string rename(std::string text, unsigned id) const {
        for (auto& c : text) {
            auto index = anchors.find(c);
            if (index != anchors.npos) c = orders[id][index];
        }
        return text;
    }
};

struct Tally {
    uint64_t exact = 0, near = 0, documents = 0, last = 0, source = 0;
};

class Neighborhood {
    std::array<bool,256> pinned{};
    std::vector<unsigned> positions;
    std::unordered_map<uint64_t,unsigned> ids;
    size_t groups;
    uint64_t scanned = 0, document = 0;

    static uint64_t encode(std::string_view word) {
        uint64_t code = 0;
        for (char c : word) code = code*26 + (c-'A');
        return code;
    }

    bool possible(std::string_view word) const {
        bool missing = false;
        for (auto i : positions) if (!pinned[static_cast<unsigned char>(word[i])]) {
            if (missing) return false;
            missing = true;
        }
        return true;
    }

    void hit(uint64_t code, bool exact) {
        auto found = ids.find(code);
        if (found == ids.end()) return;
        auto& item = counts[found->second];
        if (exact) ++item.exact;
        if (item.last != scanned) {
            item.last = scanned;
            ++item.near;
        }
        if (item.source != document) {
            item.source = document;
            ++item.documents;
        }
    }

public:
    std::vector<Tally> counts;

    explicit Neighborhood(Family const& family) : groups(family.orders.size()), counts(groups) {
        if (family.pattern.size() != 13) throw std::invalid_argument("Expected thirteen positions");
        for (unsigned i = 0; i < 13; ++i) if (family.pattern[i] != '.') positions.push_back(i);
        for (unsigned char c : family.anchors) pinned[c] = true;
        ids.reserve(groups*family.base.size());
        for (unsigned i = 0; i < groups; ++i) {
            for (auto const& text : family.base) {
                auto inserted = ids.emplace(encode(family.rename(text,i)),i);
                if (!inserted.second) throw std::invalid_argument("Duplicate text across families");
            }
        }
    }

    void scan(std::string_view text) {
        if (!std::ranges::all_of(text,uppercase)) throw std::invalid_argument("Unnormalized corpus");
        ++document;
        for (size_t i = 0; i+13 <= text.size(); ++i) {
            ++scanned;
            auto word = text.substr(i,13);
            if (!possible(word)) continue;
            auto code = encode(word);
            hit(code,true);
            uint64_t factor = 1;
            for (auto it = word.rbegin(); it != word.rend(); ++it, factor *= 26) {
                auto blank = code-factor*(*it-'A');
                for (char a = 'A'; a <= 'Z'; ++a) if (a != *it)
                    hit(blank+factor*(a-'A'),false);
            }
        }
    }

    uint64_t windows() const { return scanned; }

    void restart() {
        scanned = document = 0;
        counts.assign(groups,Tally{});
    }
};
}
