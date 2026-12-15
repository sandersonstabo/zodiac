#pragma once

#include "pattern.hpp"
#include "../units/tolerance.hpp"

namespace separators {
using namespace units;

template<class Emit>
void join(Cohort const& data, Emit emit) {
    std::array<std::array<std::vector<std::pair<std::string,Weight>>,26>,26> index;
    for (auto const& [w,n] : data.last)
        index[w[2]-'A'][w[1]-'A'].emplace_back(w,Weight(n)*data.initials[w[3]-'A']);
    for (auto const& [first,n] : data.first) {
        for (auto const& [last,m] : index[first[0]-'A'][first[2]-'A']) {
            for (unsigned i = 0; i < 26; ++i) {
                auto mass = m*n*data.initials[i];
                if (mass) emit(first+char('A'+i)+last[3]+last,mass);
            }
        }
    }
}

inline Layout shortened(bool frame) {
    auto x = read_pattern("z13").symbols;
    auto y = read_pattern("z32").symbols;
    std::erase(x,'0');
    if (frame) std::erase(y,'O');
    Layout model(x,y,"RADIANS","INCHES");
    if (frame) {
        std::erase_if(model.positions[0],[](Placement const& p) { return p.first != 5; });
        model.positions[1].clear();
    }
    return model;
}

struct Result {
    bool direct, cycles;
    unsigned changes;
};

class Transfer {
    Tables tables;
    Forms forms;
    std::array<std::vector<Family>,2> allowances;
    std::vector<unsigned> at;

public:
    explicit Transfer(Layout data, unsigned prefix = 0)
        : tables(data), forms(data) {
        for (unsigned k = 1; k <= 2; ++k) {
            for (unsigned j = 0; j < 2; ++j) {
                auto available = forms.generate(j,k,prefix).retained;
                auto& batch = allowances[k-1];
                batch.insert(batch.end(),available.begin(),available.end());
            }
        }
        for (auto c : data.old) at.push_back(data.x.find(c));
    }

    Result evaluate(std::string const& text) const {
        auto [direct,rot] = tables.evaluate(text);
        if (!rot.empty()) return {true,true,0};
        std::array<unsigned,26> letters{};
        for (unsigned i = 0; i < at.size(); ++i) letters[text[at[i]]-'A'] |= 1u << i;
        std::array<std::pair<unsigned,Set>,limit> checks{};
        unsigned size = 0;
        for (unsigned i = 0; i < letters.size(); ++i) {
            auto group = letters[i];
            if (!group) continue;
            auto bit = forms.index[group];
            if (bit == 64) return {!direct.empty(),false,3};
            auto label = tables.category('A'+i);
            checks[size++] = {label,Set{1} << bit};
        }
        for (unsigned k = 0; k < 2; ++k) {
            for (auto const& allowed : allowances[k]) {
                unsigned i = 0;
                while (i < size && (allowed[checks[i].first] & checks[i].second)) ++i;
                if (i == size) return {!direct.empty(),true,k+1};
            }
        }
        return {!direct.empty(),true,3};
    }
};
}
