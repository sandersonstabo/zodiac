#pragma once

#include "regions.hpp"
#include "../units/tolerance.hpp"
#include <numeric>

namespace shortwords {
inline constexpr auto countLabels = units::labels+1;
inline constexpr auto fields = countLabels*countLabels*countLabels*countLabels;
using Rule = std::array<uint32_t,8>;
using Paths = std::vector<Rule>;
using Costs = std::array<Paths,9>;

struct Converter {
    std::array<uint32_t,countLabels> masks{};
    std::array<unsigned,8> order{};
    std::array<unsigned,64> groups{};
    std::array<unsigned,26> classes{};
    std::array<unsigned,countLabels> examples{};
    unsigned valid = 0;

    Converter(units::Layout const& layout, units::Forms const& data) {
        if (layout.old.size()!=8 || layout.alphabet.size()!=units::labels)
            throw std::invalid_argument("Unexpected signs or unit letters");
        classes.fill(units::residual);
        masks.back() = alphabet;
        for (unsigned i = 0; i < units::labels; ++i) {
            unsigned c = layout.alphabet[i]-'A';
            masks[i] = 1u << c;
            masks.back() ^= masks[i];
            classes[c] = i;
        }
        for (unsigned j = 0; j < countLabels; ++j) examples[j] = std::countr_zero(masks[j]);
        for (unsigned j = 0; j < 8; ++j) {
            auto s = layout.old[j];
            auto r = repeated.find(s);
            order[j] = r!=repeated.npos ? r : 4+single.find(s);
            if (order[j]>=8) throw std::invalid_argument("Unexpected sign");
        }
        for (unsigned g = 1; g < data.index.size(); ++g) {
            auto at = data.index[g];
            if (at==64) continue;
            ++valid;
            for (unsigned j = 0; j < 8; ++j)
                if (g&(1u<<j)) groups[at] |= 1u<<order[j];
        }
    }

    unsigned code(Values const& fields) const {
        unsigned id = 0;
        for (auto c : fields) id = id * countLabels + classes[c];
        return id;
    }

    Values point(unsigned code) const {
        Values v;
        for (unsigned j = 4; j-- > 0;) {
            v[j] = examples[code%countLabels];
            code /= countLabels;
        }
        return v;
    }

    static void exclude(Rule row, uint32_t label, unsigned signs, Paths& result) {
        for (unsigned i = signs; i; i &= i-1)
            if (!(row[std::countr_zero(i)] & label)) {
                result.push_back(row);
                return;
            }
        for (unsigned i = signs; i; i &= i-1) {
            auto j = std::countr_zero(i);
            if (row[j]==label) continue;
            auto part = row;
            part[j] ^= label;
            result.push_back(part);
            row[j] = label;
        }
    }

    void convert(units::Family const& f, Paths& answer) const {
        Rule r{};
        for (unsigned c = 0; c < countLabels; ++c)
            for (auto u = f[c]; u; u &= u-1)
                for (unsigned i = groups[std::countr_zero(u)]; i; i &= i-1)
                    r[std::countr_zero(i)] |= masks[c];
        if (std::ranges::find(r,0)!=r.end()) return;
        Paths todo{r}, scratch;
        for (unsigned c = 0; c < units::labels; ++c) {
            unsigned required = 0, possible = 0;
            for (unsigned j = 0; j < 8; ++j) {
                if (r[j]&masks[c]) possible |= 1u<<j;
                if (r[j]==masks[c]) required |= 1u<<j;
            }
            for (unsigned j = 0; j < valid; ++j) {
                if (f[c] & (uint64_t{1}<<j)) continue;
                auto forbidden = groups[j];
                if ((forbidden&possible)!=forbidden || (forbidden&required)!=required) continue;
                scratch.clear();
                for (auto const& row : todo) exclude(row,masks[c],forbidden,scratch);
                todo.swap(scratch);
            }
        }
        answer.insert(answer.end(),todo.begin(),todo.end());
    }
};

inline Paths compress(Converter const& converter, units::Forms& source, unsigned tolerance) {
    Paths out;
    for (unsigned order = 0; order < 2; ++order)
        for (auto const& f : source.generate(order,tolerance).retained)
            converter.convert(f,out);
    std::ranges::sort(out);
    out.erase(std::unique(out.begin(),out.end()),out.end());
    return out;
}

inline bool applies(Rule const& row, Values const& v) {
    return ((row[0]>>v[0]) & (row[1]>>v[1]) & (row[2]>>v[2]) & (row[3]>>v[3]) & 1)!=0;
}

inline void combine(std::vector<Domain>& rows) {
    bool changed;
    do {
        changed = false;
        for (size_t i = 0; i < rows.size(); ++i) {
            for (size_t j = i+1; j < rows.size();) {
                unsigned count = 0, place = 0;
                for (unsigned k = 0; k < 4; ++k) if (rows[i][k]!=rows[j][k]) {
                    ++count;
                    place = k;
                }
                if (count!=1) {
                    ++j;
                    continue;
                }
                rows[i][place] |= rows[j][place];
                rows[j] = rows.back();
                rows.pop_back();
                changed = true;
            }
        }
    } while (changed);
}

struct Choice {
    Domain box;
    unsigned cost;
};

inline void account(Union& found, std::vector<Domain>& rows, unsigned cost, std::vector<Choice>& output) {
    std::ranges::sort(rows,[](auto const& a, auto const& b) {
        auto m = volume(a), n = volume(b);
        return m==n ? a<b : m>n;
    });
    rows.erase(std::unique(rows.begin(),rows.end()),rows.end());
    auto offset = found.disjoint.size();
    for (auto const& d : rows) found.add(d);
    std::vector<Domain> added(found.disjoint.begin()+offset,found.disjoint.end());
    combine(added);
    for (auto const& d : added) output.push_back({d,cost});
    combine(found.disjoint);
}

inline std::vector<Choice> minimum(Costs const& levels, Values const& v) {
    Union found;
    std::vector<Choice> result;
    constexpr Domain full{alphabet,alphabet,alphabet,alphabet};
    for (unsigned cost = 0; cost < levels.size(); ++cost) {
        std::vector<Domain> rows;
        for (auto const& r : levels[cost])
            if (applies(r,v)) rows.push_back({r[4],r[5],r[6],r[7]});
        account(found,rows,cost,result);
        if (found.disjoint.size()==1 && found.disjoint.front()==full) break;
    }
    return result;
}

struct Thresholds {
    units::Layout layout;
    units::Forms forms;
    Converter converter;
    std::vector<std::vector<Choice>> ranges;

    explicit Thresholds(units::Layout input) : layout(std::move(input)), forms(layout),
        converter(layout,forms), ranges(fields) {}

    std::array<size_t,9> build() {
        Costs levels;
        std::array<size_t,9> sizes;
        for (unsigned i = 0; i < levels.size(); ++i) {
            levels[i] = compress(converter,forms,i);
            sizes[i] = levels[i].size();
        }
        #pragma omp parallel for schedule(dynamic,8)
        for (unsigned j = 0; j < fields; ++j) {
            auto v = converter.point(j);
            auto outer = converter.examples.back();
            if ((v[2]!=outer && (v[0]==v[2] || v[1]==v[2] || v[2]==v[3])) ||
                (v[0]!=outer && v[0]==v[1])) continue;
            ranges[j] = minimum(levels,v);
        }
        return sizes;
    }

    template<typename Emit>
    void each(Values const& v, Domain const& d, Emit const& emit) const {
        uint64_t seen = 0;
        for (auto const& term : ranges[converter.code(v)]) {
            Domain part;
            for (unsigned j = 0; j < 4; ++j) part[j] = d[j]&term.box[j];
            auto n = volume(part);
            if (n) {
                emit(part,term.cost);
                seen += n;
            }
        }
        if (seen!=volume(d)) throw std::logic_error("Incomplete error profile");
    }
};
}
