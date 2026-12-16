#include "vocabulary.hpp"
#include "changes.hpp"
#include <iostream>
#include <set>

int main(int argc, char** argv) {
    if (argc < 2 || argc > 4) return 1;
    spacing::Corpus corpus(spacing::data(argc,argv),{13,32});
    spacing::Editor model(corpus);
    std::set<std::string> names;
    std::string code,text;
    std::cout << "source\twidth\tstart\tsite\tunchanged\tchanged\tchoices\n";
    while (std::cin >> code) {
        if (!(std::cin >> text) || !names.insert(code).second) return 2;
        for (size_t n : {13,32}) {
            if (text.size() < n || (text.size() == 32 && n == 13)) continue;
            for (size_t start = 0; start+n <= text.size(); ++start) {
                auto result = model.revise(std::string_view(text).substr(start,n));
                for (size_t j = 0; j < n; ++j) {
                    std::cout << code << '\t' << n << '\t' << start+1 << '\t' << start+j+1 << '\t'
                              << result.mass.literal << '\t' << result.mass.error << '\t';
                    for (size_t c = 0; c < 26; ++c)
                        std::cout << (c ? "," : "") << result.ways[j][c];
                    std::cout << '\n';
                }
            }
        }
    }
    return std::cin.eof() && std::cout && !names.empty() ? 0 : 3;
}
