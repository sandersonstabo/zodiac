#pragma once

#include "factors.hpp"
#ifdef __AVX512F__
#include <immintrin.h>
#endif

namespace exhaustive {
struct Counts {
    uint64_t total{};
    std::array<uint64_t,2> better{}, tied{};

    void add(Counts const& other) {
        total += other.total;
        for (unsigned i = 0; i < 2; ++i) {
            better[i] += other.better[i];
            tied[i] += other.tied[i];
        }
    }
};

struct JointCount {
    Counts direct, constrained;

    void add(JointCount const& other) {
        direct.add(other.direct);
        constrained.add(other.constrained);
    }
};

struct Eligibility {
    Bits left{}, right{}, same{}, needed{};

    Bits choices(Bits chosen) const {
        Bits extra = needed & ~chosen;
        if (!extra) return ((left & chosen) ? right & ~chosen : 0u) | (same & chosen);
        if (!(left & chosen) || !std::has_single_bit(extra)) return 0;
        return right & extra;
    }
};

inline bool cycles(std::string_view signs, std::string_view text, std::string_view other) {
    if (signs.empty()) return true;
    std::string cycle;
    for (char c : text)
        if (signs.find(c) != signs.npos && cycle.find(c) == cycle.npos) cycle += c;
    if (cycle.size() != signs.size()) throw std::logic_error("Unknown sign in first message");
    auto fits = [&](std::string_view source) {
        size_t step = cycle.size();
        for (char c : source) {
            auto index = cycle.find(c);
            if (index == cycle.npos) continue;
            if (step != cycle.size() && step != index) return false;
            step = (index+1) % cycle.size();
        }
        return true;
    };
    return fits(text) && fits(other);
}

struct Restrictions {
    std::array<Eligibility,1u << (max_groups-2)> masks{};
    Bits alphabet_mask;

    Restrictions(Separation const& split, std::string const& first_text, std::string const& other = {},
                 std::optional<Letters> const& capacities = {})
        : alphabet_mask((1u << split.radix)-1) {
        auto allowed = [&](Bits set) -> Bits {
            std::string symbols;
            bool closed = false;
            while (set) {
                char c = split.names[std::countr_zero(set)];
                symbols += c;
                closed |= std::ranges::count(first_text,c) > 1;
                set &= set-1;
            }
            if (!cycles(symbols,first_text,other)) return 0;
            if (!capacities) return alphabet_mask;
            Bits answer = 0;
            for (unsigned j = 0; j < split.radix; ++j) {
                auto limit = (*capacities)[j];
                if (limit == symbols.size() || (!closed && limit > symbols.size())) answer |= 1u << j;
            }
            return answer;
        };
        unsigned edge = 1u << split.outer;
        for (unsigned i = 0; i < edge; ++i)
            masks[i] = {allowed(i|edge),allowed(i|2*edge),allowed(i|3*edge),alphabet_mask & ~allowed(i)};
    }

    Eligibility push(Eligibility state, unsigned i, unsigned letter) const {
        auto rule = masks[i];
        Bits flag = 1u << letter;
        auto replace = [flag](Bits a, Bits b) { return (a & ~flag) | (b & flag); };
        return {replace(state.left,rule.left),replace(state.right,rule.right),
                replace(state.same,rule.same),replace(state.needed,rule.needed)};
    }
};

using Cutoffs = std::array<uint32_t,2>;

struct Comparison {
    Bits below{}, equal{};
};

inline Comparison compare(Stripe const& row, int32_t budget, Bits active) {
#ifdef __AVX512F__
    auto a = _mm512_load_si512(row.costs);
    auto b = _mm512_load_si512(row.costs+16);
    auto bound = _mm512_set1_epi32(budget);
    Bits low = _mm512_cmplt_epi32_mask(a,bound) | (Bits(_mm512_cmplt_epi32_mask(b,bound)) << 16);
    Bits eq = _mm512_cmpeq_epi32_mask(a,bound) | (Bits(_mm512_cmpeq_epi32_mask(b,bound)) << 16);
    return {low & active, eq & active};
#else
    Comparison found;
    for (Bits todo = active; todo; todo &= todo-1) {
        unsigned v = std::countr_zero(todo);
        auto cost = static_cast<int32_t>(row.costs[v]);
        if (cost < budget) found.below |= 1u << v;
        if (cost == budget) found.equal |= 1u << v;
    }
    return found;
#endif
}

class Paired {
    Factors const& terms;
    Restrictions const& rules;
    Cutoffs threshold;
    Digits digits{};
    std::array<unsigned char,26> members{};
    JointCount results{};

    void measure(Sum const& value, Eligibility state) {
        unsigned size = terms.split.radix;
        results.direct.total += size*size;
        for (unsigned u = 0; u < size; ++u) {
            Bits right = state.choices(1u << u);
            results.constrained.total += std::popcount(right);
            uint32_t left = value.base + value.left.costs[u];
            for (unsigned p = 0; p < 2; ++p) {
                if (p) left += value.extra + value.change.costs[u];
                auto answer = compare(value.right,static_cast<int32_t>(threshold[p])-static_cast<int32_t>(left),
                                      rules.alphabet_mask);
                results.direct.better[p] += std::popcount(answer.below);
                results.direct.tied[p] += std::popcount(answer.equal);
                results.constrained.better[p] += std::popcount(answer.below & right);
                results.constrained.tied[p] += std::popcount(answer.equal & right);
            }
        }
    }

    void visit(unsigned d, Sum const& value, Eligibility state, unsigned first, unsigned limit) {
        if (d == terms.split.outer) {
            measure(value,state);
            return;
        }
        for (unsigned i = first; i < limit; ++i) {
            digits[d] = i;
            unsigned next = members[i] | (1u << d);
            members[i] = static_cast<unsigned char>(next);
            Sum accumulated = value;
            terms.stages[d+1].update(accumulated,digits);
            auto choices = rules.push(state,next,i);
            if (d+1 == terms.split.outer) measure(accumulated,choices);
            else visit(d+1,accumulated,choices,0,terms.split.radix);
            members[i] ^= 1u << d;
        }
    }

public:
    Paired(Factors const& factors, Restrictions const& restrictions, Cutoffs cutoffs)
        : terms(factors), rules(restrictions), threshold(cutoffs) {
        if (std::ranges::max(threshold) > width*1000000)
            throw std::out_of_range("Cutoff exceeds supported integer range");
    }

    JointCount run(unsigned first, unsigned limit) {
        if (first >= limit || limit > terms.split.radix || (!terms.split.outer && (first || limit != 1)))
            throw std::invalid_argument("Invalid range of outer assignments");
        results = {};
        Sum initial;
        terms.stages[0].update(initial,digits);
        visit(0,initial,rules.masks[0],first,limit);
        return results;
    }
};

inline JointCount evaluate(Factors const& factors, Restrictions const& rules, Cutoffs thresholds) {
    unsigned n = factors.split.outer ? factors.split.radix : 1;
    std::array<JointCount,26> pieces{};
#ifdef _OPENMP
#pragma omp parallel for schedule(static,1)
#endif
    for (unsigned i = 0; i < n; ++i) pieces[i] = Paired(factors,rules,thresholds).run(i,i+1);
    JointCount total;
    for (auto const& x : pieces) total.add(x);
    return total;
}
}
