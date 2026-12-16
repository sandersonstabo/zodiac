#include "../../src/spacing/deviations.hpp"
#include <cassert>

int main() {
    lapses::Alphabet key{"abc","de","f","gh"};
    std::string signs = "abddcceabcdff";
    std::string text = "AABBAABAAABCC";
    auto values = spacing::evaluate(signs,text,key);
    for (size_t i = 0; i < text.size(); ++i) {
        for (size_t j = 0; j < key.size(); ++j) {
            if (key[j].empty()) {
                assert(!values[i].hidden[j]);
                continue;
            }
            unsigned answer = 0;
            for (size_t letter = 0; letter < key.size(); ++letter) {
                std::string sequence;
                for (size_t k = 0; k < text.size(); ++k)
                    if ((i == k ? j : size_t(text[k]-'A')) == letter)
                        sequence += i == k ? '\0' : signs[k];
                std::string order = key[letter];
                size_t best = sequence.size();
                do {
                    size_t cost = 0;
                    for (size_t k = 0; k < sequence.size(); ++k)
                        cost += sequence[k] && sequence[k] != order[k%order.size()];
                    best = std::min(best,cost);
                } while (std::next_permutation(order.begin(),order.end()));
                answer += best;
            }
            assert(values[i].hidden[j] == answer);
        }
    }
}
