#include "../../src/reversal/directions.hpp"
#include "../../src/reversal/route.hpp"
#include <cassert>

using namespace reversal;
using Key = std::map<char,char>;

bool fragment(std::string const& order, std::string const& word) {
    std::string projected;
    for (char c : word) if (order.find(c) != order.npos) projected += c;
    std::string expanded = order;
    while (expanded.size() < order.size()+projected.size()) expanded += order;
    return expanded.find(projected) != expanded.npos;
}

bool possible(Key const& key, std::string const& x, std::string const& y) {
    std::map<char,std::string> groups;
    for (auto [sign,value] : key) groups[value] += sign;
    for (auto [value,order] : groups) {
        do {
            if (fragment(order,x) && fragment(order,y)) break;
            if (!std::next_permutation(order.begin(),order.end())) return false;
        } while (true);
    }
    return true;
}

bool admit(Key const& initial, std::string const& x, std::string const& y,
           std::string const& first, std::string const& second) {
    for (unsigned i = 0; i+first.size()+second.size() <= y.size(); ++i)
        for (unsigned j = i+first.size(); j+second.size() <= y.size(); ++j) {
            auto key = initial;
            auto lock = [&](unsigned p, std::string const& word) {
                for (char a : word) if (key.emplace(y[p++],a).first->second != a) return false;
                return true;
            };
            if (lock(i,first) && lock(j,second) && possible(key,x,y)) return true;
        }
    return false;
}

void compare(std::string x, std::string const& y, std::string a, std::string b, std::string alphabet) {
    Counts census;
    auto signs = Pattern(x).distinct;
    auto visit = [&](auto next, Key k) -> void {
        if (k.size() < signs.size()) {
            char sign = signs[k.size()];
            for (char letter : alphabet) {
                k[sign] = letter;
                next(next,k);
            }
            return;
        }
        if (!possible(k,x,y)) return;
        unsigned mask = 0;
        std::string active;
        for (char s : signs)
            if (std::ranges::count(x,s) > 1 && (a+b).find(k[s]) != x.npos) active += s;
        for (unsigned i = 0; i < 8; ++i) {
            auto left = a, right = b;
            if (i & 2) std::reverse(left.begin(),left.end());
            if (i & 4) std::reverse(right.begin(),right.end());
            if (i & 1) std::swap(left,right);
            if (admit(k,x,y,left,right)) mask |= 1u << i;
        }
        ++census[active][mask];
    };
    visit(visit,{});
    assert(census == Directions(x,y,a,b).count(alphabet.size()));
}

int main() {
    compare("xyxz","axbycaez","AB","BC","ABCD");
    compare("x1y2x","aybxbyc1","ABC","BB","ABC");
    compare("ACFA","BFACFDE","BA","AAC","ABC");
    compare("xzzxy","acbzydzb","BD","BCA","ABCDE");
    assert(in_order("EFILWILLEBNAEASYENONIECIDARAPDEATH",reversal::end()) == "LIFEWILLBEANEASYONEINPARADICEDEATH");
    auto order = routes::Order{2,1,0,3,5,4};
    assert(in_order("ABCD",restrict_to(order,1,4)) == "BACD");
    assert(in_order("WXYZ",restrict_to(order,2,4)) == "WXZY");
}
