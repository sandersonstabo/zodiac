#include "../../src/exhaustive/pairs.hpp"
#include <cassert>

using namespace exhaustive;

struct Weights {
    uint32_t operator[](unsigned i) const {
        return ((i * 13u) ^ (i >> 8)) % 233;
    }
};

uint32_t score(std::string_view text, std::string_view prefix) {
    Sequence digits;
    for (int i = 0; i < width; ++i) digits[i] = text[i]-'A';
    uint32_t total = 0;
    for (auto id : contexts(digits,prefix)) total += Weights{}[id];
    return total;
}

void verify(std::string const& code, std::string const& other, std::string const& prefix,
            unsigned radix, std::optional<Letters> const& cap) {
    Factors terms(code,prefix,Weights{},radix);
    Restrictions restrictions(terms.split,code,other,cap);
    Space legal(code,std::string(width,'.'),cap.value_or(Letters{}),other,
                cap ? Rulebook::historical : Rulebook::rotation);
    auto& split = terms.split;
    Digits digits{};
    Cutoffs cutoffs = {score(std::string(width,'A'),""),score(std::string(width,'B'),prefix)};
    std::string word(width,'.');
    JointCount totals{};
    auto add = [&](Counts& target, uint32_t plain, uint32_t after) {
        ++target.total;
        target.better[0] += plain < cutoffs[0];
        target.better[1] += after < cutoffs[1];
        target.tied[0] += plain == cutoffs[0];
        target.tied[1] += after == cutoffs[1];
    };
    auto visit = [&](auto& self, unsigned i) -> void {
        if (i < split.names.size()) {
            for (unsigned k = 0; k < radix; ++k) {
                digits[i] = k;
                self(self,i+1);
            }
            return;
        }
        for (unsigned j = 0; j < width; ++j) word[j] = 'A'+digits[split.names.find(code[j])];
        auto f = terms.at(digits);
        auto plain = score(word,""), after = score(word,prefix);
        auto u = digits[split.outer], v = digits[split.outer+1];
        assert(f.value(u,v,false) == plain);
        assert(f.value(u,v,true) == after);
        add(totals.direct,plain,after);
        if (legal.contains(word)) add(totals.constrained,plain,after);
    };
    visit(visit,0);
    auto answer = evaluate(terms,restrictions,cutoffs);
    auto check = [](Counts x, Counts y) {
        assert(x.total == y.total);
        assert(x.better == y.better);
        assert(x.tied == y.tied);
    };
    check(answer.direct,totals.direct);
    check(answer.constrained,totals.constrained);
    assert(answer.constrained.total != 0);
}

int main() {
    auto short_text = read_pattern("z13").symbols;
    auto long_text = read_pattern("z32").symbols;
    verify(short_text,long_text,"MEIS",3,{});
    verify("ABCDEAFGDHABC","","AND",4,{});
    verify("AAAAABBBBBCCC","","WITH",26,Letters{1,1,1});
    verify("AAAAABBBBBCCC","","",26,{});
    Letters mixed{2,1,2,1};
    verify("ABABAXXXCDCDC","","Q",4,mixed);
    for (uint32_t target = 0; target < 20; ++target) {
        Stripe row;
        for (unsigned v = 0; v < lanes; ++v) row.costs[v] = v % 11;
        auto result = compare(row,target,alphabet);
        for (unsigned v = 0; v < lanes; ++v) {
            assert(((result.below >> v)&1) == (v<26 && v%11<target));
            assert(((result.equal >> v)&1) == (v<26 && v%11==target));
        }
    }
}
