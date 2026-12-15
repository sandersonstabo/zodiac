#include "passages.hpp"
#include "quotation.hpp"

#include <filesystem>
#include <iostream>

namespace {
std::string load(std::filesystem::path const& path) {
    std::ifstream file(path);
    std::string text, word;
    while (file >> word) text += word;
    if (!file.eof() || text.empty()) throw std::runtime_error("Missing excerpt");
    return text;
}
}

int main(int argc, char** argv) {
    if (argc != 2) return 1;
    std::filesystem::path dir(argv[1]);
    auto quoted = load(dir / "books" / "quoted.txt");
    auto published = load(dir / "books" / "published.txt");
    std::vector<std::string> samples{published};
    std::vector<std::string> labels{"libretto"};
    for (auto& book : passages::load((dir / "texts.tsv").string())) {
        if (!book.name.starts_with("savoy") && book.name != "mikado") continue;
        size_t length = book.letters.size();
        if (length < published.size()) throw std::runtime_error("Short comparison");
        for (size_t i = 0; i < 12; ++i) {
            auto offset = i * (length - published.size()) / 11;
            if (book.name == "mikado" && offset < 10500 && offset + published.size() > 7000) continue;
            samples.push_back(book.letters.substr(offset, published.size()));
            labels.push_back(book.name + "-" + std::to_string(offset + 1));
        }
    }
    std::cout << "width\tsample\texact\tone\ttwo\tthree\tfour\tfive_or_more\n";
    for (size_t n : {13, 32}) {
        if (quoted.size() < n) throw std::invalid_argument("Quotation too short");
        std::vector<std::array<size_t, 6>> counts(samples.size());
        #pragma omp parallel for schedule(dynamic, 1)
        for (size_t i = 0; i < samples.size(); ++i) {
            for (size_t start = 0; start + n <= quoted.size(); ++start) {
                quotation::Pattern pattern(std::string_view(quoted).substr(start, n));
                ++counts[i][std::min(5, pattern.nearest(samples[i]))];
            }
        }
        for (size_t i = 0; i < samples.size(); ++i) {
            std::cout << n << '\t' << labels[i];
            for (auto count : counts[i]) std::cout << '\t' << count;
            std::cout << '\n';
        }
    }
}
