#pragma once

#include "../spacing/counts.hpp"
#include <numeric>

namespace boxes {
using namespace spacing;

using Sets = std::vector<uint32_t>;

inline uint32_t bit(char c) { return 1u << (c-'A'); }

inline Sets exact(std::string_view text) {
    Sets result;
    for (auto c : text) {
        if (!capital(c)) throw std::invalid_argument("Invalid text");
        result.push_back(bit(c));
    }
    return result;
}

inline Number size(Options row) {
    Number count = 1;
    for (auto allowed : row) count *= std::popcount(allowed);
    return count;
}

struct Shape {
    size_t width;
    bool bounded;
    std::vector<std::pair<size_t,size_t>> words;

    enum class Role { Free, Fixed, Impossible };

    Role type(size_t i, size_t j) const {
        for (auto [l,r] : words) {
            if (i >= r || j <= l) continue;
            return i == l && j == r ? Role::Fixed : Role::Impossible;
        }
        return Role::Free;
    }

    Weight k() const {
        Weight n = width;
        for (auto [l,r] : words) n -= r-l;
        return 25*n;
    }
};

struct Result {
    Counts mass;
    Path literal;
    Path error;

    void include(Result const& x) {
        mass.add(x.mass);
        if (x.literal.count > literal.count) literal = x.literal;
        if (x.error.count > error.count) error = x.error;
    }

    Path const& best(Weight k, bool soft) const {
        if (soft && error.count > literal.count*k) return error;
        return literal;
    }
};

struct Store {
    Corpus const& corpus;
    std::array<std::unordered_map<std::string,Hits>,4> memory;
    std::array<Number,maximum+1> scales;

    explicit Store(Corpus const& source) : corpus(source) {
        scales[1] = 1;
        for (size_t i = 2; i <= maximum; ++i) scales[i] = scales[i-1]*source.tokens;
    }

    Hits find(Part p, Options segment) {
        auto& bank = memory[size_t(p)];
        std::string key(reinterpret_cast<char const*>(segment.data()),segment.size_bytes());
        auto it = bank.find(key);
        if (it != bank.end()) return it->second;
        if (bank.size() >= 240000) bank.clear();
        auto answer = corpus.index(p,segment.size()).restricted(segment);
        bank.emplace(std::move(key),answer);
        return answer;
    }

    Result run(Shape const& shape, Options row) {
        auto n = row.size();
        if (n != shape.width || n > maximum || !n) throw std::invalid_argument("Invalid shape");
        std::array<Paths,maximum+1> rows;
        rows[n].literal.count = 1;
        rows[n].total.literal = 1;
        Weight unseen = 0;
        for (auto choice : row) {
            if (!choice || choice>alphabet) throw std::invalid_argument("Invalid choice");
            unseen += std::popcount(choice)-1;
        }
        for (size_t i = n; i-- > 0;) {
            for (size_t j = i+1; j <= n; ++j) {
                auto role = shape.type(i,j);
                if (role == Shape::Role::Impossible) continue;
                auto p = shape.bounded ? Part::Word : part(i,j,n);
                auto segment = row.subspan(i,j-i);
                auto h = find(p,segment);
                if (role == Shape::Role::Fixed) {
                    h.different = 0;
                    h.near = absent;
                    if (!std::ranges::all_of(segment,[](auto k){return std::has_single_bit(k);}))
                        throw std::invalid_argument("Expected supplied unit word");
                }
                if (!h.equal && !h.different) continue;
                auto& here = rows[i];
                auto const& index = corpus.index(p,j-i);
                auto const& after = rows[j];
                auto const& scale = scales[j-i];
                here.total.add(join({scale*h.equal,scale*h.different},after.total));
                if (h.first != absent) {
                    auto const& x = index[h.first];
                    Number weight = scale*x.count;
                    here.literal.improve(weight,x.text,x.text,after.literal);
                    here.error.improve(weight,x.text,x.text,after.error);
                }
                if (h.near != absent) {
                    auto const& x = index[h.near];
                    std::string spelling(x.text);
                    for (size_t a = 0; a < spelling.size(); ++a)
                        if (!(segment[a]&bit(spelling[a]))) spelling[a] = char('A'+std::countr_zero(segment[a]));
                    here.error.improve(scale*x.count,x.text,spelling,after.literal);
                }
            }
        }
        auto& completed = rows[0];
        completed.total.error += unseen * completed.total.literal;
        return {std::move(completed.total),std::move(completed.literal),std::move(completed.error)};
    }
};
}
