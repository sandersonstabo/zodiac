#pragma once
#include "orders.hpp"
#include "../reading.hpp"
#include <set>

namespace reversal {
enum class Edit : unsigned { insert = 12, replace = 13, remove = 14 };

inline unsigned width(Edit kind) { return unsigned(kind); }

struct AlphabetChanges {
    std::array<std::array<bool,128>,128> found{};

    void record(std::string_view raw, std::string_view normalized) {
        if (raw.size() != normalized.size()) throw std::invalid_argument("Unaligned input");
        for (unsigned i = 0; i < raw.size(); ++i) found.at(normalized[i]).at(raw[i]) = true;
    }

    bool accepts(char old, char next) const {
        return old == next || found[old][next];
    }
};

inline AlphabetChanges observed() {
    AlphabetChanges changes;
    std::ifstream f("data/solutions/edits.tsv");
    std::string code,raw,expected;
    unsigned offset;
    while (f >> code >> offset >> raw >> expected) changes.record(raw,expected);
    if (!f.eof() || expected.empty()) throw std::invalid_argument("Missing edits");
    return changes;
}

using Position = uint8_t;
constexpr Position free_slot = 15;
constexpr unsigned edge_count = 91;

struct Equality {
    Position i,j;
    unsigned index() const { return j*(j-1)/2+i; }
};

struct Rule {
    uint16_t id;
    Position site, fill;
    std::array<Equality,2> tail{};

    bool accepts(std::string_view w) const {
        for (auto [i,j] : tail) if (w[i] != w[j]) return false;
        return true;
    }
};

struct Repair {
    std::array<char,extent> text;
    Position slot;
    char old;

    static Repair make(std::string_view w, Edit edit, Rule const& rule) {
        auto [id,site,fill,tail] = rule;
        Repair candidate;
        candidate.slot = site;
        candidate.old = edit == Edit::insert ? '-' : w[site];
        for (unsigned i = 0; i < extent; ++i) {
            if (edit == Edit::remove) candidate.text[i] = w[i+(i >= site)];
            else if (i == site) candidate.text[i] = fill == free_slot ? '*' : w[fill];
            else candidate.text[i] = w[i-(edit == Edit::insert && i > site)];
        }
        return candidate;
    }

    template<class Visit>
    void expand(Edit edit, Visit visit) const {
        std::string word(text.data(),extent);
        if (edit == Edit::remove) visit(word,old,'-');
        else if (word[slot] != '*') visit(word,old,word[slot]);
        else {
            for (char a = 'A'; a <= 'Z'; ++a) {
                word[slot] = a;
                visit(std::as_const(word),old,a);
            }
        }
    }
};

class Index {
    Edit kind;
    std::vector<std::vector<Rule>> buckets;

    static unsigned bucket(unsigned a, unsigned b, unsigned c) {
        return (a*edge_count+b)*edge_count+c;
    }

    void include(std::string signs, uint16_t id, Position at) {
        char removed = kind == Edit::remove ? 0 : signs[at];
        if (kind == Edit::remove) signs.insert(at,1,0);
        else if (kind == Edit::insert) signs.erase(at,1);
        else signs[at] = 0;
        auto copy = removed ? signs.find(removed) : signs.npos;
        Rule rule{id,at,copy == signs.npos ? free_slot : Position(copy)};
        Position first[128]{};
        unsigned used = 0, n = 0, extra = 0;
        std::array<unsigned,3> slots{};
        for (Position j = 0; j < signs.size(); ++j) {
            unsigned char c = signs[j];
            if (!c) continue;
            if (!first[c]) first[c] = j+1;
            else {
                Position i = first[c]-1;
                Equality pair{i,j};
                if (n < 3 && !(used & (1u<<i))) {
                    slots[n++] = pair.index();
                    used |= (1u<<i) | (1u<<j);
                } else rule.tail.at(extra++) = pair;
            }
        }
        if (n != 3) throw std::logic_error("Need three reference pairs");
        buckets[bucket(slots[0],slots[1],slots[2])].push_back(rule);
    }

public:
    Index(Orders const& orders, Edit edit)
        : kind(edit),buckets(edge_count*edge_count*edge_count) {
        for (unsigned i = 0; i < orders.sample.size(); ++i)
            for (Position j = 0; j < std::max(extent,width(kind)); ++j)
                include(orders.sample[i].signs,i,j);
    }

    template<class Visit>
    void each(std::string_view word, Visit visit) const {
        struct Entry { unsigned mask,number; };
        Entry row[edge_count];
        unsigned n = 0, seen[26]{};
        for (unsigned j = 0; j < word.size(); ++j) {
            auto& bitset = seen[word[j]-'A'];
            for (auto same = bitset; same; same &= same-1) {
                unsigned i = std::countr_zero(same);
                row[n++] = {(1u<<j) | (1u<<i),j*(j-1)/2+i};
            }
            bitset |= 1u<<j;
        }
        for (unsigned i = 0; i < n; ++i) for (unsigned j = i+1; j < n; ++j) {
            if (row[i].mask & row[j].mask) continue;
            unsigned both = row[i].mask | row[j].mask;
            unsigned base = bucket(row[i].number,row[j].number,0);
            for (unsigned k = j+1; k < n; ++k) {
                if (row[k].mask & both) continue;
                for (auto const& rule : buckets[base+row[k].number]) {
                    if (!rule.accepts(word)) continue;
                    if (kind == Edit::replace && rule.fill != free_slot && word[rule.fill] == word[rule.site]) continue;
                    if (kind == Edit::remove && rule.site && word[rule.site] == word[rule.site-1]) continue;
                    visit(rule.id,Repair::make(word,kind,rule));
                }
            }
        }
    }
};
}
