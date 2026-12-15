#include "../../src/exhaustive/search.hpp"
#include <cassert>

using namespace exhaustive;

struct Synthetic {
    uint32_t operator[](unsigned address) const {
        unsigned n = 1;
        while (address >= first[n+1]) ++n;
        address -= first[n];
        uint32_t score = 0;
        for (unsigned j = 0; j < n; ++j) {
            unsigned value = address % 27;
            if (value != 26) score += (value * 11 + j * 7 + n) % 9;
            address /= 27;
        }
        return score;
    }

    uint32_t plain(std::string_view word) const {
        uint32_t sum = 0;
        for (int i = 0; i < width; ++i) {
            int n = std::min(i+1,5);
            for (int j = 0; j < n; ++j) sum += ((word[i-j]-'A') * 11 + j * 7 + n) % 9;
        }
        return sum;
    }
};

void verify(std::string code, std::string revealed, Letters const& capacity, bool paired) {
    Synthetic weights;
    Space space(code,revealed,capacity,paired ? read_pattern("z32").symbols : "");
    std::vector<Candidate> readings;
    std::string candidate = revealed;
    auto enumerate = [&](auto const& self, int i) -> void {
        if (i == width) {
            Sequence signals{};
            if (!encrypt(candidate,capacity,signals) || encode(signals) != labels(code)) return;
            if (paired) {
                for (char c : Pattern(candidate).distinct) {
                    std::string group;
                    for (int j = 0; j < width; ++j)
                        if (candidate[j] == c && group.find(code[j]) == std::string::npos) group += code[j];
                    if (!rotations_fit(group,code,read_pattern("z32").symbols)) return;
                }
            }
            assert(space.contains(candidate));
            readings.emplace_back(weights.plain(candidate),candidate);
            return;
        }
        auto before = code.find(code[i]);
        if (revealed[i] != '.') self(self,i+1);
        else if (before < static_cast<size_t>(i)) {
            candidate[i] = candidate[before];
            self(self,i+1);
        } else {
            for (int c = 0; c < 26; ++c) if (capacity[c]) {
                candidate[i] = 'A' + c;
                self(self,i+1);
            }
        }
    };
    enumerate(enumerate,0);
    std::ranges::sort(readings);
    assert(space.total == readings.size());
    Top top(11);
    Search(weights,top).run(space);
    auto head = readings;
    if (head.size() > 11) head.resize(11);
    assert(top.ordered() == head);
    Rank all{100000};
    Search(weights,all).run(space);
    assert(all.better == readings.size() && !all.equal);
    assert(!readings.empty());
    for (size_t i : {size_t{0},readings.size()/2,readings.size()-1}) {
        auto threshold = readings[i].first;
        Rank rank{threshold};
        Search(weights,rank).run(space);
        assert(rank.better == static_cast<uint64_t>(std::ranges::count_if(readings,
            [threshold](auto const& x){ return x.first < threshold; })));
        assert(rank.equal == static_cast<uint64_t>(std::ranges::count_if(readings,
            [threshold](auto const& x){ return x.first == threshold; })));
    }
}

int main() {
    Letters cap{};
    cap[0] = 2;
    for (int i = 1; i <= 5; ++i) cap[i] = 1;
    Sequence code{};
    std::string known = "ABCDABAEDFCAB";
    assert(encrypt(known,cap,code));
    auto cipher = encode(code);
    verify(cipher,hidden(known,cipher,5),cap,false);
    verify(cipher,known,cap,false);
    std::string forced(width,'.');
    for (int i = 0; i < width; ++i) if (cipher[i] == cipher.front()) forced[i] = 'A';
    verify(cipher,forced,cap,false);
    Letters simple{};
    simple[0] = 1;
    simple[1] = 2;
    simple[2] = 3;
    simple[3] = 4;
    simple[4] = 3;
    verify(read_pattern("z13").symbols,std::string(width,'.'),simple,true);
}
