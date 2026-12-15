#pragma once

#include "linkage/evidence.hpp"
#include "history.hpp"

namespace phrase {

inline std::string strip(std::string_view signs) {
    std::string kept;
    for (char c : signs) if (std::ranges::count(signs,c) == 1) kept += c;
    return kept;
}

inline std::string transfer(std::string_view alphabet, std::string_view key,
                            std::string_view order = linkage::signature) {
    if (key.size() != alphabet.size()) throw std::invalid_argument("Ill-sized key");
    std::string out;
    for (char c : order) out += key.at(alphabet.find(c));
    return out;
}

struct Fit {
    std::array<char,7> literals{};
    int base{};

    int compare(std::string_view v) const {
        int result = base;
        for (size_t i = 0; i < 7; ++i) {
            auto value = v[i < 5 ? i : (i == 5 ? 2 : 4)];
            result += literals[i] != '.' && literals[i] != value;
        }
        return result;
    }
};

inline Fit read(std::string_view x, std::string_view guess, int gap = 0) {
    if (guess.size() != x.size()) throw std::invalid_argument("Incorrect reading length");
    auto at = [&](char c) { return guess.at(x.find(c)); };
    auto second = [&](char c) { return guess.at(x.find(c,x.find(c)+1)); };
    Fit result{{at('['),at('z'),at('A'),at('E'),at('M'),second('A'),second('M')},gap};
    for (auto c : std::string_view("N0")) {
        int counts[26]{}, known = 0, largest = 0;
        for (size_t i = 0; i < x.size(); ++i) {
            if (x[i] != c || guess[i] == '.') continue;
            ++known;
            largest = std::max(largest,++counts[guess[i]-'A']);
        }
        result.base += known-largest;
    }
    return result;
}

inline std::vector<Fit> options(std::string_view x, std::string const& guess) {
    if (!std::ranges::all_of(guess,uppercase)) throw std::invalid_argument("Bad guess");
    if (x.size() == guess.size()) return {read(x,guess)};
    std::vector<Fit> out;
    if (guess.size()+1 == x.size()) {
        for (size_t i = 0; i < x.size(); ++i)
            out.push_back(read(x,guess.substr(0,i)+"."+guess.substr(i),1));
    } else if (guess.size() == x.size()+1) {
        for (size_t i = 0; i < guess.size(); ++i)
            out.push_back(read(x,guess.substr(0,i)+guess.substr(i+1),1));
    }
    return out;
}

struct Evaluation {
    double total{}, density{}, peak{};
    std::string best;
};

inline Evaluation evaluate(std::string_view x, std::string_view predicted, linkage::Model const& m) {
    if (predicted.size() != 5 || x.size() != 13) throw std::invalid_argument("Bad input shape");
    std::array<int,128> key{};
    double p = 1;
    for (size_t i = 0; i < 5; ++i) {
        int label = predicted[i]-'A';
        if (label < 0 || label >= m.base) throw std::invalid_argument("Invalid label");
        key[linkage::signature[i]] = label;
        p *= m.prior(label);
    }
    Evaluation result;
    auto n = m.base;
    std::array<bool,13> repeated{};
    std::array<double const*,13> table{};
    for (size_t i = 0; i < x.size(); ++i) {
        repeated[i] = x.find(x[i]) < i;
        table[i] = m.probabilities[std::min(size_t(m.degree),i+1)].data();
    }
    auto modulus = m.probabilities[m.degree].size() / m.base;
    for (int a = 0; a < n; ++a) for (int b = 0; b < n; ++b) for (int c = 0; c < n; ++c) {
        key['N'] = a;
        key['0'] = b;
        key['K'] = c;
        double value = 1;
        size_t id = 0;
        for (size_t i = 0; i < x.size(); ++i) {
            auto letter = key[x[i]];
            auto next = id*n + letter;
            value *= table[i][next];
            if (repeated[i]) value /= m.prior(letter);
            id = next%modulus;
        }
        result.total += value;
        if (value > result.peak) {
            result.best.clear();
            for (auto sign : x) result.best += static_cast<char>('A'+key[sign]);
            result.peak = value;
        }
    }
    result.density = result.total/p;
    return result;
}

}
