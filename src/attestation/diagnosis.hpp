#pragma once

#include "../rotation.hpp"
#include "../solution.hpp"

namespace attestation::diagnosis {
using Key = std::array<char,128>;

struct Column {
    std::string x,y;

    bool holds() const {
        std::string distinct;
        for (auto const* part : {&x,&y})
            for (char s : *part) if (distinct.find(s) == distinct.npos) distinct += s;
        return rotations_fit(distinct,x,y);
    }
};

struct Damage {
    unsigned total = 0, visible = 0, unique = 0, position = 0;
    uint64_t choices = 0;

    bool operator==(Damage const&) const = default;
};

struct Cuts {
    uint64_t positions = 0;
    unsigned distinct = 0;
    unsigned repeated = 0;
    bool operator==(Cuts const&) const = default;
};

struct Report {
    std::string errors;
    Cuts shortCuts, longCuts;
    std::array<Damage,2> inserted{};
    bool operator==(Report const&) const = default;
};

inline Cuts fixes(Key const& key, Column const& col, std::string_view word, char label, bool first) {
    Cuts out;
    size_t rank = 0;
    for (size_t i = 0; i < word.size(); ++i) {
        if (key[word[i]] != label) continue;
        Column shorter = col;
        (first ? shorter.x : shorter.y).erase(rank++,1);
        if (!shorter.holds()) continue;
        out.positions |= uint64_t(1) << i;
        out.distinct += i == 0 || word[i-1] != word[i];
        out.repeated += word.find(word[i]) != word.rfind(word[i]);
    }
    return out;
}

inline void damage(Key const& key, Column const& col, std::string_view y, char sign, Damage& counts) {
    char label = key[sign];
    std::string changed(y);
    size_t rank = 0;
    for (size_t i = 0; i <= y.size(); ++i) {
        if (i && key[y[i-1]] == label) ++rank;
        if (i && y[i-1] == sign) continue;
        ++counts.total;
        Column longer = col;
        longer.y.insert(rank,1,sign);
        if (longer.holds()) continue;
        ++counts.visible;
        changed.insert(i,1,sign);
        auto r = fixes(key,longer,changed,label,false);
        if (!(r.positions & (uint64_t(1) << i))) throw std::logic_error("Missing original");
        counts.unique += r.distinct == 1;
        counts.position += std::popcount(r.positions) == 1;
        counts.choices += r.distinct;
        changed.erase(i,1);
    }
}

inline Report diagnose(Key const& key, std::string_view x, std::string_view y) {
    if (x.size() > 63 || y.size() > 63) throw std::invalid_argument("Too many sites");
    std::array<Column,26> parts;
    for (char s : x) parts.at(key.at(s)-'A').x += s;
    for (char s : y) parts.at(key.at(s)-'A').y += s;
    Report result;
    for (int i = 0; i < 26; ++i) if (!parts[i].holds()) result.errors += char('A'+i);
    if (result.errors.size() == 1) {
        auto a = result.errors.front();
        auto const& col = parts[a-'A'];
        result.shortCuts = fixes(key,col,x,a,true);
        result.longCuts = fixes(key,col,y,a,false);
    }
    if (result.errors.empty()) for (size_t j = 0; j < y.size(); ++j) if (j == y.find(y[j])) {
        bool repeat = y.rfind(y[j]) != j;
        damage(key,parts[key[y[j]]-'A'],y,y[j],result.inserted[repeat]);
    }
    return result;
}
}
