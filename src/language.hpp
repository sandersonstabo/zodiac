#pragma once

#include <array>
#include <cmath>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace language {
using Documents = std::vector<std::string>;
using Path = std::filesystem::path;

inline void append_letters(std::string& target, std::string_view text) {
    for (char c : text) {
        if (c >= 'a' && c <= 'z') target += static_cast<char>(c - 'a' + 'A');
        else if (c >= 'A' && c <= 'Z') target += c;
    }
}

inline std::string document(Path const& path, bool tagged = false) {
    std::ifstream input(path);
    if (!input) throw std::runtime_error("Cannot open " + path.string());
    std::string token, text;
    while (input >> token) {
        auto end = tagged ? token.rfind('/') : std::string::npos;
        if (tagged && end == std::string::npos) throw std::invalid_argument("Missing word tag");
        append_letters(text, std::string_view(token).substr(0, end));
    }
    if (!input.eof() || text.empty()) throw std::runtime_error("Invalid document " + path.string());
    return text;
}

inline Documents general(Path const& dir) {
    std::ifstream input(dir / "general.txt");
    Documents texts;
    std::string line;
    while (std::getline(input, line)) {
        if (line.empty()) throw std::invalid_argument("Empty reference document");
        texts.emplace_back(std::move(line));
    }
    if (!input.eof() || texts.empty()) throw std::runtime_error("Missing general corpus");
    return texts;
}

inline constexpr std::array earlyFiles{
    "1969-07-31-letter-sf-examiner.txt", "1969-07-31-letter-vallejo-times-herald.txt",
    "1969-07-31-letter.txt", "1969-08-04-examiner.txt", "1969-10-13-examiner.txt",
    "1969-11-09-chronicle.txt", "1969-12-20-melvin.txt"};

struct Sources {
    Documents train;
    Documents held;
    Documents letters;
    Documents later;

    explicit Sources(Path const& dir) {
        auto brown = dir / "brown";
        std::ifstream list(brown / "cats.txt");
        std::string name, category;
        int i = 0;
        while (list >> name >> category) {
            auto& split = ++i % 5 ? train : held;
            split.push_back(document(brown / name, true));
        }
        if (!list.eof() || i != 500) throw std::runtime_error("Incomplete Brown corpus");
        for (auto file : earlyFiles)
            letters.push_back(document(dir / "letters" / file));
        for (auto file : {"1970-04-20-my-name-is.txt", "1970-04-28-chronicle.txt", "1970-06-26-chronicle-cipher.txt",
                          "1970-07-24-chronicle.txt", "1970-07-26-chronicle.txt", "1970-10-27-avery.txt",
                          "1971-03-13-times.txt"})
            later.push_back(document(dir / "letters" / file));
    }
};

class Model {
    static constexpr int order = 5;
    std::array<std::vector<uint32_t>, order + 1> counts;
    std::array<std::vector<uint32_t>, order> contexts;

public:
    explicit Model(Documents const& texts) {
        size_t entries = 1;
        for (auto& level : counts) {
            level.resize(entries);
            entries *= 26;
        }
        for (int k = 1; k < order; ++k) contexts[k].resize(counts[k].size());
        for (auto const& text : texts) {
            counts[0][0] += text.size();
            for (size_t i = 0; i < text.size(); ++i) {
                size_t code = 0;
                for (int j = 0; j < order && i + j < text.size(); ++j) {
                    auto letter = text[i + j];
                    if (letter < 'A' || letter > 'Z') throw std::invalid_argument("Unnormalized text");
                    if (j) ++contexts[j][code];
                    code = code * 26 + (letter - 'A');
                    ++counts[j + 1][code];
                }
            }
        }
    }

    double probability(std::string_view context, char next) const {
        auto digit = next - 'A';
        double p = (counts[1][digit] + 0.5) / (counts[0][0] + 13.0);
        size_t prefix = 0;
        size_t place = 1;
        for (size_t depth = 1; depth < order && depth <= context.size(); ++depth) {
            prefix += (context[context.size() - depth] - 'A') * place;
            auto total = contexts[depth][prefix];
            if (!total) break;
            p = (counts[depth + 1][prefix * 26 + digit] + 8 * p) / (total + 8);
            place *= 26;
        }
        return p;
    }
};

struct Scores {
    double english{};
    double author{};
    double peer{};
};

struct Mixture {
    Model const& english;
    Model const& author;
    Model const& peer;

    Scores score(std::string_view guess, int width) const {
        if (guess.empty()) throw std::invalid_argument("Empty guess");
        Scores scores;
        for (size_t i = 0; i < guess.size(); ++i) {
            auto context = guess.substr(0, i);
            auto e = english.probability(context, guess[i]);
            auto a = .75 * e + .25 * author.probability(context, guess[i]);
            auto p = .9 * a + .1 * peer.probability(context, guess[i]);
            scores.english += std::log(e);
            scores.author += std::log(a);
            scores.peer += std::log(p);
        }
        auto scale = static_cast<double>(width) / guess.size();
        return {scale * scores.english, scale * scores.author, scale * scores.peer};
    }
};
}
