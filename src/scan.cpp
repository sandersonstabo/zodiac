#include "scan.hpp"
#include <iostream>

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    auto short_code = read_pattern("z13");
    auto long_code = read_pattern("z32");
    std::string line;
    uint64_t letters = 0, documents = 0, matches = 0;
    while (std::getline(std::cin, line)) {
        auto split = line.find('\t');
        if (split == std::string::npos) throw std::invalid_argument("Expected document identifier and text");
        std::string_view record(line);
        auto id = record.substr(0, split);
        Book book(record.substr(split + 1));
        ++documents;
        letters += book.letters.size();
        auto emit = [&](size_t offset, bool whole, std::string_view window) {
            std::cout << id << '\t' << offset << '\t' << whole << '\t' << window << '\n';
            ++matches;
        };
        book.scan(short_code, emit);
        book.scan(long_code, emit);
    }
    std::cout.flush();
    std::cerr << documents << " documents, " << letters << " letters, " << matches << " matches\n";
    return !std::cin.eof() || !std::cout || !documents;
}
