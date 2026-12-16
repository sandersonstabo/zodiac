#pragma once

#include "positions.hpp"
#include <fstream>
#include <sstream>

namespace attestation::positions {
using Bits = __uint128_t;

inline int weight(Bits mask) {
    return std::popcount(uint64_t(mask)) + std::popcount(uint64_t(mask >> 64));
}

inline int bottom(Bits mask) {
    return uint64_t(mask) ? std::countr_zero(uint64_t(mask)) : 64+std::countr_zero(uint64_t(mask >> 64));
}

struct Repair {
    std::string action, site, glyph, signsY, text;

    static Repair parse(std::string const& line) {
        std::istringstream in(line);
        Repair r;
        for (auto field : {&r.action,&r.site,&r.glyph,&r.signsY,&r.text})
            if (!std::getline(in,*field,'\t') || field->empty()) throw std::invalid_argument("Incomplete repair");
        return r;
    }
};

struct Repairs {
    using Matrix = std::array<std::array<Bits,35>,35>;
    Matrix equal{}, next{};
    Bits allow = 0;
    std::vector<Repair> rows;

    bool add(Repair const& r) {
        if (r.signsY.size() != r.text.size() || !std::ranges::all_of(r.text,uppercase))
            throw std::invalid_argument("Invalid reading");
        std::array<std::string,26> groups;
        std::array<int,256> key;
        key.fill(-1);
        for (size_t i = 0; i < r.text.size(); ++i) {
            unsigned char c = r.signsY[i];
            int v = r.text[i]-'A';
            if (key[c] >= 0 && key[c] != v) throw std::invalid_argument("Contradictory signs");
            if (key[c] < 0) groups[v].push_back(c);
            key[c] = v;
        }
        for (auto const& g : groups) if (!rotations_fit(g,"",r.signsY)) return false;
        if (rows.size() == 128) throw std::overflow_error("Too many passing repairs");
        Bits bit = Bits(1) << rows.size();
        std::string symbols = std::string(signs)+"N0K";
        size_t spare = 0;
        for (unsigned char c : symbols) if (key[c] < 0) {
            while (spare < groups.size() && !groups[spare].empty()) ++spare;
            if (spare == groups.size()) throw std::invalid_argument("Insufficient spare letters");
            key[c] = spare;
            groups[spare++].push_back(c);
        }
        for (int i = 0; i < 35; ++i) {
            auto c = uint8_t(symbols[i]);
            auto const& g = groups[key[c]];
            auto successor = g[(g.find(c)+1)%g.size()];
            for (int j = 0; j < 35; ++j) {
                if (key[c] == key[uint8_t(symbols[j])]) equal[i][j] |= bit;
                if (symbols[j] == successor) next[i][j] |= bit;
            }
        }
        rows.push_back(r);
        allow |= bit;
        return true;
    }

    std::array<Bits,2> classify(Sites const& sites) const {
        auto [a,e,m,h,z] = sites;
        std::array<int,13> x{a,e,32,z,33,34,33,m,33,h,32,a,m};
        Bits remaining = allow;
        for (int i = 0; i < 12; ++i) {
            auto u = x[i];
            Bits pending = remaining;
            for (int j = i+1; pending && j < 13; ++j) {
                auto v = x[j];
                auto matches = pending & equal[u][v];
                remaining &= ~(matches & ~next[u][v]);
                pending ^= matches;
                if (u == v) break;
            }
            if (!remaining) return {};
        }
        Bits duplicate = 0;
        for (int i = 0; i < 10; ++i) for (int j = i+1; j < 10; ++j)
            if (x[i] != x[j]) duplicate |= equal[x[i]][x[j]];
        return {remaining,remaining & ~duplicate};
    }

    explicit Repairs(std::istream& in) {
        std::string line;
        if (!std::getline(in,line) || !line.starts_with("action\tsite\tglyph\tsigns\ty\t"))
            throw std::invalid_argument("Invalid columns");
        while (std::getline(in,line)) add(Repair::parse(line));
        if (!in.eof() || rows.empty()) throw std::invalid_argument("No eligible repairs");
    }
    Repairs() = default;
};
}
