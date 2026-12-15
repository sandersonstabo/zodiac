#pragma once

#include <array>
#include <fstream>
#include <stdexcept>
#include <string>
#include <string_view>

using Letters = std::array<int, 26>;

class Solution {
    std::array<char, 128> key{};

public:
    Letters capacity{};

    explicit Solution(std::string const& code) {
        std::ifstream input("data/solutions/" + code + "-key.tsv");
        std::string line;
        while (std::getline(input, line)) {
            if (!line.empty() && line.back() == '\r') line.pop_back();
            if (line.size() != 3 || line[1] != '\t' || line[0] < '!' || line[0] > '~' || line[2] < 'A' || line[2] > 'Z')
                throw std::invalid_argument("Invalid key entry");
            auto& letter = key.at(static_cast<unsigned char>(line[0]));
            if (letter) throw std::invalid_argument("Duplicate key entry");
            letter = line[2];
            ++capacity[letter - 'A'];
        }
        if (!input.eof()) throw std::runtime_error("Cannot read key");
    }

    char assignment(unsigned char sign) const {
        return key.at(sign);
    }

    std::string decode(std::string_view cipher) const {
        std::string plain;
        for (unsigned char sign : cipher) {
            auto letter = assignment(sign);
            if (!letter) throw std::invalid_argument("Sign missing from key");
            plain += letter;
        }
        return plain;
    }
};
