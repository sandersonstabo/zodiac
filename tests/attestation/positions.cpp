#include "../../src/attestation/positions.hpp"
#include <cassert>
#include <random>
#include <set>

namespace {
using namespace attestation::positions;

std::string shortSigns(Sites slots) {
    auto [a,e,m,h,z] = slots;
    return {signs[a],signs[e],'N',signs[z],'0','K','0',signs[m],'0',signs[h],'N',signs[a],signs[m]};
}

void direct(Tables const& t, Sites slots) {
    auto x = shortSigns(slots);
    auto masks = t.classify(slots);
    for (size_t i = 0; i < t.readings.size(); ++i) {
        auto y = t.readings[i];
        std::array<std::string,26> groups;
        for (int j = 0; j < 32; ++j)
            if (int(signs.find(signs[j])) == j) groups[y[j]-'A'] += signs[j];
        std::array<char,128> key{};
        for (int j = 0; j < 32; ++j) key[signs[j]] = y[j];
        int free = 0;
        for (char c : std::string_view("N0K")) {
            while (!groups.at(free).empty()) ++free;
            groups[free] += c;
            key[c] = 'A'+free;
        }
        std::set<char> local;
        for (char c : x) local.insert(key[c]);
        bool legal = true;
        for (auto const& group : groups)
            if (!rotations_fit(group,x,signs)) legal = false;
        bool loose = true;
        for (auto [u,word] : std::array<std::pair<char,std::string_view>,2>{{{x[7],x},{'O',signs}}}) {
            auto gap = word.substr(word.find(u)+1,word.rfind(u)-word.find(u)-1);
            for (char c : groups[key[u]-'A'])
                if (c != u && gap.find(c) == std::string_view::npos) loose = false;
        }
        Set bit = Set(1) << i;
        assert(bool(masks.looser & bit) == loose);
        assert(bool(masks.rotation & bit) == legal);
        assert(bool(masks.simple & bit) == (legal && local.size() == 8));
    }
}
}

int main() {
    std::mt19937 rng(4590710);
    auto indices = singleton();
    Pattern y{std::string(signs)};
    for (int run = 0; run < 4; ++run) {
        Tables t;
        for (int width = 3; width <= 22; ++width) {
            std::array<char,128> k{};
            for (char s : y.distinct) k[s] = 'A'+rng()%width;
            k['O'] = 'Z';
            if (run % 2 == 0) k['C'] = 'Y';
            if (run >= 2) k['9'] = k['C'];
            std::string word;
            for (char c : signs) word += k[c];
            t.add(word);
        }
        direct(t,actual);
        for (int i = 0; i < 240; ++i) {
            std::shuffle(indices.begin(),indices.end(),rng);
            Sites p;
            std::copy_n(indices.begin(),5,p.begin());
            direct(t,p);
        }
    }
}
