#include "../../src/intervals/phrases.hpp"
#include <cassert>
#include <random>

using namespace intervals;

unsigned distance(Layout const& item, std::string_view word) {
    auto cost = [&](Bits m) {
        unsigned largest = 0;
        std::array<unsigned,26> n{};
        for (auto b = m; b; b &= b-1) largest = std::max(largest,++n[word[std::countr_zero(b)]-'A']);
        return unsigned(std::popcount(m))-largest;
    };
    unsigned miss = cost(item.triple);
    for (auto group : item.pairs) miss += cost(group);
    return miss;
}

void check(Facts const& f, Layout const& item) {
    unsigned flags = 0, total = 0, far = 0;
    Bits intersection = UINT32_MAX;
    for (auto b : {item.pairs[0],item.pairs[1],item.pairs[2],item.triple}) {
        if (!b) {
            flags |= regular;
            continue;
        }
        std::array<unsigned,3> endpoints;
        unsigned n = 0;
        for (; b; b &= b-1) endpoints[n++] = std::countr_zero(b);
        auto start = endpoints[0], end = endpoints[n-1];
        if (n==2) far = std::max(far,end-start);
        if (n==3 && start+end==2*endpoints[1]) flags |= regular;
        total += end-start;
        intersection &= (UINT32_MAX<<start) & (UINT32_MAX>>(31-end));
    }
    unsigned n = item.triple?13:32;
    if (intersection) flags |= common;
    if (far>=n-2) flags |= extreme;
    if (total>=(item.triple?28:50)) flags |= mean;
    if (total>=(item.triple?28:63)) flags |= actual;
    assert(f.flags==flags && f.total==total && f.maximum==far);
}

int main() {
    Matrix index;
    Marginal first, second;
    std::mt19937 gen(53919);
    std::vector<std::string> words{"AAAAAAAAAAAAA","ABCDEFGHIJKLM","AAABBCDDEEFFG","ABBACDDCEAABB"};
    for (unsigned i = 0; i<50; ++i) {
        std::string text(13,'A');
        for (char& c : text) c += gen()%6;
        words.push_back(text);
    }
    for (unsigned i = 0; i<words.size(); ++i) (i%2 ? first : second).observe(index,words[i]);
    first.add(second);
    for (unsigned n : {13,32}) {
        auto signs = read_pattern(n==13?"z13":"z32").symbols;
        for (unsigned i = 0; i<800; ++i) {
            std::shuffle(signs.begin(),signs.end(),gen);
            auto item = Layout::read(signs);
            check(Facts(item),item);
            if (n==32) continue;
            Scores oracle;
            for (auto const& word : words) {
                auto errors = distance(item,word);
                oracle += {errors==0,errors<=1};
            }
            auto got = first.scores(index,item);
            assert(oracle.exact==got.exact && oracle.close==got.close);
        }
    }
    std::vector<bool> used(reversal::patterns);
    enumerate(13,[&](Layout item) {
        std::ranges::sort(item.pairs);
        auto [a,b,c] = item.pairs;
        auto id = index.map.index(a,b,c,item.triple);
        assert(!used.at(id));
        used[id] = true;
    });
    assert(std::ranges::find(used,false)==used.end());
}
