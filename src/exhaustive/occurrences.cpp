#include "profile.hpp"
#include "../language.hpp"
#include <iostream>
#include <map>
#include <unordered_map>

namespace exhaustive {
using Occurrences = std::array<uint64_t,3>;

class Index {
    static constexpr size_t bits = (1 << 20) - 1;
    static constexpr uint64_t highest = [] {
        uint64_t result = 1;
        for (int i = 1; i < width; ++i) result *= 26;
        return result;
    }();
    std::unordered_map<uint64_t, Occurrences> counts;
    std::map<std::string,uint64_t> records;
    std::vector<uint8_t> present = std::vector<uint8_t>(bits + 1);

    static uint64_t prefix(std::string_view text) {
        uint64_t value = 0;
        for (int i = 0; i < width; ++i) value = value * 26 + (text[i] - 'A');
        return value;
    }

    void add(uint64_t code, unsigned source) {
        if (!present[code & bits]) return;
        auto iter = counts.find(code);
        if (iter != counts.end()) ++iter->second[source];
    }

public:
    void collect(std::string const& text) {
        if (text.size() != width || !std::ranges::all_of(text,uppercase))
            throw std::invalid_argument("Expected thirteen uppercase letters");
        auto code = prefix(text);
        present[code & bits] = true;
        counts.try_emplace(code,Occurrences{});
        records.emplace(text,code);
    }

    void scan(std::string_view text, unsigned source) {
        if (text.size() < width) return;
        if (!std::ranges::all_of(text,uppercase) || source >= 3)
            throw std::invalid_argument("Invalid training text");
        uint64_t code = prefix(text);
        add(code,source);
        for (size_t j = width; j < text.size(); ++j) {
            code = (code - (text[j-width]-'A') * highest) * 26 + (text[j]-'A');
            add(code,source);
        }
    }

    void train(language::Path const& input) {
        std::ifstream stream(input / "general.txt");
        size_t n = 0;
        std::string line;
        while (std::getline(stream,line)) if (n++ % 97 != 0) scan(line,0);
        if (n != 1244 || !stream.eof()) throw std::runtime_error("Incomplete book input");
        language::Sources sources(input);
        for (auto const& text : sources.train) scan(text,1);
        for (auto const& text : sources.letters) scan(text,2);
    }

    void print(std::ostream& output) const {
        output << "reading\tbooks\tbrown\tletters\n";
        for (auto const& [text,code] : records) {
            output << text;
            for (auto n : counts.at(code)) output << '\t' << n;
            output << '\n';
        }
    }
};
}

int main(int argc, char** argv) {
    if (argc != 2) throw std::invalid_argument("Expected training directory");
    exhaustive::Index index;
    std::string word;
    while (std::cin >> word) index.collect(word);
    if (!std::cin.eof()) throw std::runtime_error("Missing words");
    index.train(argv[1]);
    index.print(std::cout);
    return std::cout ? 0 : 1;
}
