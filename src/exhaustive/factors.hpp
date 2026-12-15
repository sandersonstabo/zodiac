#pragma once

#include "search.hpp"
#include <numeric>

namespace exhaustive {
constexpr unsigned lanes = 32;

struct alignas(64) Stripe {
    uint32_t costs[lanes]{};

    Stripe& operator+=(Stripe const& rhs) {
        for (unsigned i = 0; i < lanes; ++i) costs[i] += rhs.costs[i];
        return *this;
    }
};

struct Sum {
    Stripe left, right, change;
    uint32_t base{}, extra{};

    uint32_t value(unsigned u, unsigned v, bool conditioned) const {
        return base + left.costs[u] + right.costs[v] + (conditioned ? extra + change.costs[u] : 0);
    }
};

using Digits = std::array<unsigned char, max_groups>;

struct Separation {
    std::string names;
    unsigned outer{}, radix{};

    explicit Separation(std::string const& code, unsigned alphabet_size = 26)
        : names(Pattern(code).distinct), radix(alphabet_size) {
        if (code.size() != width || names.size() < 2 || names.size() > max_groups || !radix || radix > 26)
            throw std::invalid_argument("Invalid dimensions for two independent signs");
        outer = static_cast<unsigned>(names.size()-2);
        uint64_t best = UINT64_MAX;
        std::string order = names;
        std::ranges::sort(order);
        do {
            std::array<unsigned,128> positions{};
            for (unsigned i = 0; i < order.size(); ++i) positions.at(static_cast<unsigned char>(order[i])) = i;
            Bits last = 0;
            uint64_t cost = 0;
            for (int i = 0; i < width; ++i) {
                last |= 1u << positions[static_cast<unsigned char>(code[i])];
                auto side = last >> outer;
                if (side == 3 || (i < 4 && side == 2)) {
                    cost = UINT64_MAX;
                    break;
                }
                unsigned base = last & ((1u << outer)-1);
                unsigned level = std::bit_width(base);
                uint64_t weight = side ? 10 : 3;
                if (i < 4) weight *= 2;
                cost += (weight << (5*level)) + (1u << (4*std::popcount(base)));
                if (i >= 4) {
                    last = 0;
                    for (int j = i-3; j <= i; ++j) last |= 1u << positions[static_cast<unsigned char>(code[j])];
                }
            }
            if (cost < best) {
                best = cost;
                names = order;
            }
        } while (std::next_permutation(order.begin(),order.end()));
        if (best == UINT64_MAX) throw std::invalid_argument("Every pair occurs together");
    }
};

struct Window {
    unsigned origin{};
    std::array<unsigned,max_groups> coefficient{};

    Window(std::string_view word, std::string_view prefix, Separation const& split) {
        if (word.size() > 5 || prefix.size() + word.size() > 5 || !std::ranges::all_of(prefix,uppercase))
            throw std::invalid_argument("Invalid five-letter window");
        for (char c : prefix) origin = 27 * origin + (c-'A');
        for (char c : word) {
            origin *= 27;
            for (auto& factor : coefficient) factor *= 27;
            ++coefficient.at(split.names.find(c));
        }
        for (unsigned k = 1, block = 27; k < prefix.size() + word.size(); ++k, block *= 27) origin += block;
    }
};

template<class T>
struct Lookup {
    std::array<unsigned,max_groups> axes{};
    unsigned size{}, radix{};
    std::vector<T> table;

    explicit Lookup(Window const& f, Separation const& split) : radix(split.radix) {
        unsigned count = 1;
        for (unsigned i = 0; i < split.outer; ++i) {
            if (!f.coefficient[i]) continue;
            axes[size++] = i;
            count *= radix;
        }
        table.resize(count);
    }

    unsigned level() const { return size ? axes[size-1]+1 : 0; }

    T const& operator()(Digits const& digits) const {
        unsigned at = 0;
        for (unsigned i = 0; i < size; ++i) at = radix*at + digits[axes[i]];
        return table[at];
    }

    template<class Model>
    void fill(Window const& f, unsigned axis, Model const& model, bool deduct = false) {
        for (unsigned i = 0; i < table.size(); ++i) {
            unsigned at = i, source = f.origin;
            for (unsigned j = size; j--;) {
                source += (at % radix) * f.coefficient[axes[j]];
                at /= radix;
            }
            auto add = [deduct](uint32_t& total, uint32_t amount) {
                total += deduct ? 0u-amount : amount;
            };
            if constexpr (std::is_same_v<T, Stripe>) {
                for (unsigned k = 0; k < radix; ++k)
                    add(table[i].costs[k], model[source+k*f.coefficient[axis]]);
            } else add(table[i],model[source]);
        }
    }
};

struct Stage {
    std::vector<Lookup<Stripe>> left, right, change;
    std::vector<Lookup<uint32_t>> base, extra;

    void update(Sum& sum, Digits const& assigned) const {
        for (auto const& term : left) sum.left += term(assigned);
        for (auto const& term : right) sum.right += term(assigned);
        for (auto const& term : change) sum.change += term(assigned);
        for (auto const& term : base) sum.base += term(assigned);
        for (auto const& term : extra) sum.extra += term(assigned);
    }
};

struct Factors {
    Separation split;
    std::array<Stage,max_groups> stages;

    template<class Model>
    Factors(std::string const& code, std::string_view prefix, Model const& model, unsigned radix = 26)
        : split(code,radix) {
        if (prefix.size() > 4) throw std::invalid_argument("Prefix too long");
        unsigned u = split.outer, v = u+1;
        for (int end = 1; end <= width; ++end) {
            int start = std::max(0,end-5);
            auto word = std::string_view(code).substr(start,end-start);
            Window term(word,"",split);
            bool has_left = term.coefficient[u], has_right = term.coefficient[v];
            if (has_left && has_right) throw std::logic_error("Overlapping variables in a window");
            auto build = [&]<class T>(std::vector<Lookup<T>> Stage::*dest, unsigned axis, bool adjusted) {
                Lookup<T> lookup(term,split);
                lookup.fill(term,axis,model,adjusted);
                if (adjusted) {
                    auto n = std::min(prefix.size(),5-word.size());
                    lookup.fill(Window(word,prefix.substr(prefix.size()-n),split),axis,model);
                }
                (stages[lookup.level()].*dest).push_back(std::move(lookup));
            };
            if (has_right) build(&Stage::right,v,false);
            else if (has_left) build(&Stage::left,u,false);
            else build(&Stage::base,0,false);
            if (end < 5 && !prefix.empty()) {
                if (has_right) throw std::logic_error("Right sign depends on prefix");
                if (has_left) build(&Stage::change,u,true);
                else build(&Stage::extra,0,true);
            }
        }
    }

    Sum at(Digits const& assigned) const {
        Sum sum;
        for (auto const& stage : stages) stage.update(sum,assigned);
        return sum;
    }
};
}
