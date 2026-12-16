#include "../../src/spacing/changes.hpp"
#include "../../src/spacing/vocabulary.hpp"
#include <cassert>
#include <map>

using namespace spacing;
using Strings = std::map<std::string,std::map<std::string,Weight>>;
using Distribution = std::map<std::string,std::pair<Weight,Weight>>;

Weight power(Weight base, size_t n) {
    Weight result = 1;
    while (n--) result *= base;
    return result;
}

void sequences(Frequencies const& words, size_t n, std::string prefix, std::string breaks, Weight count,
               Weight tokens, Strings& complete) {
    if (prefix.size() == n) {
        complete[prefix][breaks] += count*power(tokens,n-breaks.size());
        return;
    }
    for (auto const& [key,f] : words) {
        size_t options = prefix.empty() ? key.size() : 1;
        for (size_t start = 0; start < options; ++start) {
            auto tail = key.substr(start,n-prefix.size());
            sequences(words,n,prefix+tail,breaks+char('0'+tail.size()),count*f,tokens,complete);
        }
    }
}

bool fits(std::string const& pattern, std::string const& word) {
    for (size_t i = 0; i < pattern.size(); ++i)
        if (pattern[i] != '.' && pattern[i] != word[i]) return false;
    return true;
}

Distribution spellings(Strings const& complete) {
    Distribution probabilities;
    for (auto const& [word,groups] : complete) {
        Weight mass = 0;
        for (auto const& [cuts,f] : groups) mass += f;
        probabilities[word].first += mass;
        for (size_t i = 0; i < word.size(); ++i) {
            auto changed = word;
            for (char c = 'A'; c <= 'Z'; ++c) if (word[i] != c) {
                changed[i] = c;
                probabilities[changed].second += mass;
            }
        }
    }
    return probabilities;
}

void compare(Store& store, std::string const& pattern, Distribution const& probabilities, Strings const& paths) {
    Window trial(store,pattern);
    auto k = trial.k();
    Weight equal = 0, noisy = 0, best = 0, bestNoisy = 0;
    for (auto const& [word,f] : probabilities) if (fits(pattern,word)) {
        equal += f.first;
        noisy += k*f.first + f.second;
    }
    for (auto const& [word,groups] : paths) {
        size_t mismatch = 0;
        for (size_t i = 0; i < word.size(); ++i) mismatch += pattern[i] != '.' && pattern[i] != word[i];
        for (auto const& [breaks,f] : groups) {
            if (!mismatch) best = std::max(best,f);
            if (mismatch <= 1) bestNoisy = std::max(bestNoisy,mismatch ? f : f*k);
        }
    }
    auto const& output = trial.paths();
    assert(output.total.literal == equal);
    assert(trial.noisyMass() == noisy);
    assert(output.literal.count == best);
    assert(std::max(Number(k*output.literal.count),output.error.count) == bestNoisy);
    for (auto const& path : {output.literal,output.noisy(k)}) {
        if (!path.count) continue;
        assert(fits(pattern,path.display));
        auto result = trial.inspect(path.display);
        auto p = probabilities.at(path.display);
        assert(result.chosen.literal == p.first);
        assert(result.chosen.error == p.second);
        for (auto const& [word,f] : probabilities) if (fits(pattern,word) && word != path.display) {
            assert(result.other.literal >= f.first);
            assert(result.other.error >= f.second);
            assert(result.other.joint >= k*f.first + f.second);
        }
    }
}

void marginalization() {
    Frequencies words{{"A",2},{"B",4},{"AB",5},{"BAA",1},{"AABBA",3},{"BBABBABA",1}};
    Corpus corpus(words,{1,2,3,4});
    Store store(corpus);
    Editor editor(corpus);
    for (size_t n = 1; n <= 4; ++n) {
        Strings complete;
        sequences(words,n,"","",1,corpus.tokens,complete);
        auto probabilities = spellings(complete);
        for (auto const& [source,groups] : complete) {
            auto edits = editor.revise(source);
            for (size_t i = 0; i < source.size(); ++i) {
                auto other = source;
                for (char c = 'A'; c <= 'Z'; ++c) {
                    other[i] = c;
                    Weight expected = c == source[i] ? 0 : probabilities.at(other).first;
                    assert(edits.ways[i][c-'A'] == expected);
                }
            }
        }
        Weight all = 0;
        for (auto const& [key,f] : probabilities) all += f.first;
        assert(all == corpus.characters*power(corpus.tokens,n-1));
        for (size_t code = 0; code < power(4,n); ++code) {
            std::string pattern(n,'.');
            for (size_t i = 0; i < n; ++i) pattern[i] = ".ABC"[(code >> (i*2))%4];
            compare(store,pattern,probabilities,complete);
        }
    }
}

void bitsets() {
    Frequencies full;
    for (int i = 0; i < 463; ++i) {
        std::string name = "WAAX";
        name[1] += i/26;
        name[2] += i%26;
        full[name] = (i*3)%107+1;
    }
    Index index(full,4);
    for (auto pattern : {"....","W..X","AZ..",".B..",".ABX","WRUX","W.CZ","WQQ."}) {
        Hits expected;
        for (size_t r = 0; r < full.size(); ++r) {
            unsigned changed = 0;
            for (size_t i = 0; i < 4; ++i) changed += pattern[i]!='.' && pattern[i]!=index[r].text[i];
            if (!changed) {
                expected.equal += index[r].count;
                if (expected.first == absent) expected.first = r;
                else if (expected.second == absent) expected.second = r;
            } else if (changed == 1) {
                expected.different += index[r].count;
                if (expected.near == absent) expected.near = r;
            }
        }
        auto actual = index.lookup(pattern);
        assert(actual.equal == expected.equal && actual.different == expected.different);
        assert(actual.first == expected.first && actual.second == expected.second && actual.near == expected.near);
    }
}

void composition() {
    Frequencies words{{"A",7},{"B",11}};
    Frequencies first{{"B",3},{"TEE",1}};
    combine(words,first,4);
    assert(words.at("TEE")*20 == sum(words));
    assert(words.at("A")*90 == sum(words)*28);
    assert(words.at("B")*180 == sum(words)*115);
    auto previous = words;
    combine(words,Frequencies{{"Q",19}},3);
    assert(words.at("Q")*4 == sum(words));
    for (auto const& [word,f] : previous) assert(4*words.at(word)*sum(previous) == 3*f*sum(words));
    Weight high = 50000000000000000;
    assert(capped(high,800,high/2) == high);
    Index index({{"A",high},{"B",high-1}},1);
    auto bound = rivals(index,index.lookup("."),"A",1,800,1);
    assert(bound.joint >= Number(high-1)*800+high);
}

int main() {
    composition();
    marginalization();
    bitsets();
}
