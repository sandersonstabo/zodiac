#pragma once
#include "patterns.hpp"
#include <ranges>

namespace reversal {
struct Word {
    unsigned start;
    unsigned width;
};

struct Phrase {
    std::string text;
    std::vector<Word> movable;
    unsigned breaks = 0;

    void append(std::string_view token) {
        if (!text.empty()) breaks |= 1u << text.size();
        if (!std::ranges::equal(token,token | std::views::reverse))
            movable.push_back(Word{unsigned(text.size()),unsigned(token.size())});
        text += token;
    }

    template<class Visit>
    void orientations(Visit visit) const {
        std::string current = text;
        auto walk = [&](auto next, unsigned first, unsigned left, unsigned turns) -> void {
            if (left == 0) {
                visit(std::as_const(current),turns);
                return;
            }
            for (unsigned i = first; i+left <= movable.size(); ++i) {
                auto [start,width] = movable[i];
                auto flip = [&] { std::reverse(current.begin()+start,current.begin()+start+width); };
                flip();
                next(next,i+1,left-1,turns);
                flip();
            }
        };
        for (unsigned n = 0; n <= movable.size(); ++n) walk(walk,0,n,n);
    }

    std::string spaced() const {
        std::string out;
        for (unsigned i = 0; i < text.size(); ++i) {
            if (breaks & (1u<<i)) out += ' ';
            out += text[i];
        }
        return out;
    }
};

template<class Visit>
void phrases(std::string_view line, Visit visit, unsigned width = extent) {
    if (width < 2 || width > 14) throw std::invalid_argument("Invalid window width");
    std::vector<std::string_view> words;
    while (!line.empty()) {
        auto p = line.find(' ');
        auto w = line.substr(0,p);
        if (w.empty() || !std::ranges::all_of(w,uppercase)) throw std::invalid_argument("Invalid normalized document");
        words.push_back(w);
        if (p == line.npos) break;
        line.remove_prefix(p+1);
    }
    unsigned offset = 0, total = 0, right = 0;
    for (unsigned i = 0; i < words.size(); ++i) {
        while (right < words.size() && total < width) total += words[right++].size();
        if (total == width && right > i+1) {
            Phrase phrase;
            for (unsigned j = i; j < right; ++j) phrase.append(words[j]);
            visit(phrase,offset);
        }
        total -= words[i].size();
        offset += words[i].size();
    }
}

inline std::string brown_document(std::string const& path) {
    std::ifstream f(path);
    std::string text, token;
    while (f >> token) {
        auto end = token.rfind('/');
        if (end == token.npos) throw std::invalid_argument("Missing tag");
        auto begin = text.size();
        for (unsigned i = 0; i < end; ++i) {
            char a = token[i];
            if (uppercase(a)) text += a;
            else if ('a' <= a && a <= 'z') text += char(a-'a'+'A');
        }
        if (text.size() != begin) text += ' ';
    }
    if (text.empty()) throw std::invalid_argument("Empty Brown document");
    text.pop_back();
    return text;
}

inline std::vector<std::string> documents(std::string const& path, std::string const& pool) {
    std::vector<std::string> result;
    if (pool == "brown") {
        auto folder = path+"/brown/";
        std::ifstream f(folder+"cats.txt");
        std::string line;
        while (std::getline(f,line)) result.push_back(brown_document(folder+line.substr(0,line.find(' '))));
    } else if (pool == "books") {
        std::ifstream f(path+"/general-words.txt");
        std::string line;
        while (std::getline(f,line)) result.push_back(std::move(line));
    } else {
        std::ifstream f(path+"/texts.tsv");
        std::string line;
        while (std::getline(f,line)) {
            auto delim = line.find('\t');
            if (delim == line.npos) throw std::invalid_argument("Missing document title");
            auto name = line.substr(0,delim);
            std::string which = name == "z408" || name == "z340" ? "solved" :
                name.starts_with("1969") ? "early" : name.starts_with("197") ? "later" : "historical";
            if (pool == which) result.push_back(line.substr(delim+1));
        }
    }
    if (result.empty()) throw std::invalid_argument("No documents in pool");
    return result;
}
}
