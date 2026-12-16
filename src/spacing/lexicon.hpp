#pragma once

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <limits>
#include <span>
#include <stdexcept>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace spacing {
using Weight = uint64_t;
using Frequencies = std::unordered_map<std::string,Weight>;
inline constexpr size_t maximum = 32;
using Options = std::span<uint32_t const>;
inline constexpr uint32_t alphabet = (1u << 26)-1;
inline constexpr uint32_t absent = std::numeric_limits<uint32_t>::max();

inline bool capital(char c) {
    return c >= 'A' && c <= 'Z';
}

inline Frequencies training(std::filesystem::path const& folder) {
    std::ifstream words(folder/"general-words.txt"), plain(folder/"general.txt");
    std::string row, letters;
    Frequencies result;
    size_t documents = 0;
    while (std::getline(words,row)) {
        if (!std::getline(plain,letters)) throw std::invalid_argument("Missing normalized book");
        bool held = documents++ % 97 == 0;
        size_t offset = 0;
        for (size_t i = 0; i < row.size();) {
            if (row[i] == ' ') {
                ++i;
                continue;
            }
            size_t begin = i;
            while (i < row.size() && row[i] != ' ') {
                if (!capital(row[i]) || offset >= letters.size() || letters[offset++] != row[i++])
                    throw std::invalid_argument("Book tokenization changed letters");
            }
            if (!held) ++result[row.substr(begin,i-begin)];
        }
        if (offset != letters.size()) throw std::invalid_argument("Book was truncated");
    }
    if (!words.eof() || documents != 1244 || std::getline(plain,letters) || !plain.eof())
        throw std::invalid_argument("Wrong book sample");
    for (char c = 'A'; c <= 'Z'; ++c) ++result[std::string(1,c)];
    return result;
}

enum class Part : uint8_t { Word, Suffix, Prefix, Within };

inline Part part(size_t i, size_t j, size_t n) {
    if (i == 0) return j == n ? Part::Within : Part::Suffix;
    return j == n ? Part::Prefix : Part::Word;
}

struct Form {
    std::string text;
    Weight count;
};

struct Hits {
    Weight equal = 0, different = 0;
    uint32_t first = absent, second = absent, near = absent;
};

struct Difference {
    size_t position;
    char letter;
    Weight weight;
};

class Index {
    std::vector<Form> forms;
    std::vector<Weight> totals;
    std::vector<uint64_t> bits;
    size_t chunks = 0;
    size_t length = 0;

    size_t slot(size_t i, char c) const {
        return (26*i+(c-'A')) * chunks;
    }

    uint64_t available(size_t i, uint32_t choices, size_t block) const {
        auto exclude = std::popcount(choices) > 13;
        if (exclude) choices ^= alphabet;
        uint64_t present = 0;
        for (; choices; choices &= choices-1)
            present |= bits[(i*26+std::countr_zero(choices))*chunks+block];
        return exclude ? ~present : present;
    }

    Weight mass(uint64_t word, uint32_t base) const {
        if (!word) return 0;
        bool inverse = std::popcount(word)>32 && base+64<=size();
        Weight amount = 0;
        if (inverse) word = ~word;
        for (; word; word &= word-1) amount += forms[base+std::countr_zero(word)].count;
        return inverse ? totals[base+64]-totals[base]-amount : amount;
    }

    void account(uint64_t mask, uint32_t base, Weight& weight, uint32_t& top, uint32_t* second) const {
        if (!mask) return;
        if (top == absent) {
            top = base + std::countr_zero(mask);
            if (second && (mask & (mask-1))) *second = base + std::countr_zero(mask & (mask-1));
        } else if (second && *second == absent) {
            *second = base + std::countr_zero(mask);
        }
        if (mask == ~uint64_t(0)) {
            weight += totals[base+64] - totals[base];
            return;
        }
        for (; mask; mask &= mask-1) weight += forms[base+std::countr_zero(mask)].count;
    }

public:
    Index() = default;

    explicit Index(Frequencies rows, size_t width) : length(width) {
        if (rows.size() >= absent - 64) throw std::overflow_error("Too many spellings");
        forms.reserve(rows.size());
        for (auto const& [name,weight] : rows) {
            if (name.size() != width || !weight || !std::ranges::all_of(name,capital))
                throw std::invalid_argument("Invalid token");
            forms.push_back({name,weight});
        }
        std::ranges::sort(forms,[](Form const& a, Form const& b) {
            return a.count == b.count ? a.text < b.text : a.count > b.count;
        });
        chunks = (forms.size()+63) / 64;
        bits.assign(26*width*chunks,0);
        totals.reserve(forms.size()+1);
        totals.push_back(0);
        for (size_t i = 0; i < forms.size(); ++i) {
            totals.push_back(totals.back()+forms[i].count);
            for (size_t j = 0; j < length; ++j)
                bits[slot(j,forms[i].text[j])+i/64] |= uint64_t(1) << (i%64);
        }
    }

    Form const& operator[](uint32_t rank) const { return forms.at(rank); }
    Weight count(uint32_t rank) const { return rank == absent ? 0 : forms[rank].count; }
    Weight heaviest(size_t limit) const { return totals.at(std::min(limit,forms.size())); }
    size_t size() const { return forms.size(); }

    Hits restricted(Options options) const {
        if (options.size() != length || length > maximum) throw std::invalid_argument("Wrong row width");
        struct Test { size_t where; uint32_t mask; unsigned width; };
        std::array<Test,maximum> tests;
        size_t n = 0;
        for (size_t i = 0; i < length; ++i) {
            auto set = options[i];
            if (!set || set > alphabet) throw std::invalid_argument("Unexpected letter set");
            if (set == alphabet) continue;
            auto width = unsigned(std::popcount(set));
            size_t at = n++;
            while (at && tests[at-1].width>width) {
                tests[at] = tests[at-1];
                --at;
            }
            tests[at] = {i,set,width};
        }
        Hits result;
        if (!n) {
            result.equal = totals.back();
            if (size()) result.first = 0;
            return result;
        }
        std::array<uint64_t,maximum> failed;
        for (size_t block = 0; block < chunks; ++block) {
            uint64_t all = ~uint64_t(0);
            if (block+1 == chunks && size()%64) all = (uint64_t(1) << (size()%64))-1;
            uint64_t one = 0;
            size_t possible = 0;
            for (size_t j = 0; j < n && (one||all); ++j) {
                uint64_t match = available(tests[j].where,tests[j].mask,block);
                one &= match;
                if (all) {
                    failed[possible++] = all & ~match;
                    one |= all & ~match;
                    all &= match;
                }
            }
            if (all) {
                if (result.first == absent) result.first = block*64+std::countr_zero(all);
                result.equal += mass(all,block*64);
            }
            if (one) {
                if (result.near == absent) result.near = block*64+std::countr_zero(one);
                for (size_t j = 0; j < possible; ++j)
                    result.different += tests[j].width*mass(one & failed[j],block*64);
            }
        }
        return result;
    }

    std::vector<Difference> neighbors(std::string_view key) const {
        if (key.size() != length || !std::ranges::all_of(key,capital))
            throw std::invalid_argument("Expected complete word");
        std::vector<Difference> ways;
        for (size_t block = 0; block < chunks; ++block) {
            uint64_t exact = ~uint64_t(0);
            if (block+1 == chunks && size()%64) exact = (uint64_t(1) << (size()%64))-1;
            uint64_t either = exact;
            for (size_t j = 0; j < length && either; ++j) {
                uint64_t same = bits[slot(j,key[j])+block];
                either = (either & same) | exact;
                exact &= same;
            }
            for (uint64_t ids = either & ~exact; ids; ids &= ids-1) {
                auto const& item = forms[block*64+std::countr_zero(ids)];
                size_t pos = 0;
                while (key[pos] == item.text[pos]) ++pos;
                ways.push_back({pos,item.text[pos],item.count});
            }
        }
        return ways;
    }

    Hits lookup(std::string_view key) const {
        if (key.size() != length || length > maximum) throw std::invalid_argument("Wrong length");
        std::array<size_t,maximum> known;
        size_t n = 0;
        for (size_t j = 0; j < length; ++j) {
            if (key[j] == '.') continue;
            if (!capital(key[j])) throw std::invalid_argument("Unknown observation");
            known[n++] = slot(j,key[j]);
        }
        Hits hits;
        if (n == 0) {
            hits.equal = totals.back();
            if (size()) hits.first = 0;
            if (size() > 1) hits.second = 1;
            return hits;
        }
        for (size_t block = 0; block < chunks; ++block) {
            uint64_t exact = ~uint64_t(0);
            if (block+1 == chunks && size()%64) exact = (uint64_t(1) << (size()%64))-1;
            uint64_t either = exact;
            for (size_t k = 0; k < n && either; ++k) {
                auto present = bits[known[k]+block];
                either = (either & present) | exact;
                exact &= present;
            }
            account(exact,block*64,hits.equal,hits.first,&hits.second);
            account(either & ~exact,block*64,hits.different,hits.near,nullptr);
        }
        return hits;
    }
};

using Indices = std::array<std::array<Index,maximum+1>,4>;

struct Corpus {
    Weight tokens = 0, characters = 0;
    Indices indices;
    std::array<bool,maximum+1> prepared{};

    explicit Corpus(Frequencies const& words, std::vector<size_t> widths) {
        std::array<std::array<Frequencies,maximum+1>,4> rows;
        std::ranges::sort(widths);
        if (widths.empty() || widths.front() < 1 || widths.back() > maximum ||
                std::adjacent_find(widths.begin(),widths.end()) != widths.end() || words.empty())
            throw std::invalid_argument("Invalid corpus or widths");
        for (auto n : widths) prepared[n] = true;
        for (auto const& [word,count] : words) {
            if (!count || word.empty() || !std::ranges::all_of(word,capital))
                throw std::invalid_argument("Bad corpus word");
            if (count > (std::numeric_limits<Weight>::max()/26-characters)/word.size())
                throw std::overflow_error("Corpus too large");
            tokens += count;
            characters += count * word.size();
            if (word.size() <= widths.back()) rows[size_t(Part::Word)][word.size()][word] += count;
            for (size_t n = 1; n <= std::min(word.size(),widths.back()); ++n) {
                rows[size_t(Part::Suffix)][n][word.substr(word.size()-n)] += count;
                rows[size_t(Part::Prefix)][n][word.substr(0,n)] += count;
            }
            for (auto width : widths)
                for (size_t i = width; i <= word.size(); ++i)
                    rows[size_t(Part::Within)][width][word.substr(i-width,width)] += count;
        }
        for (size_t p = 0; p < indices.size(); ++p)
            for (size_t n = 1; n <= maximum; ++n)
                indices[p][n] = Index(std::move(rows[p][n]),n);
    }

    Index const& index(Part type, size_t length) const {
        if (type == Part::Within && !prepared.at(length)) throw std::invalid_argument("Missing window width");
        return indices[size_t(type)].at(length);
    }
};
}
