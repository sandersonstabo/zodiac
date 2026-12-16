#include "../../src/ends/placement.hpp"

#include <cassert>
#include <random>

namespace {

std::string edge_order(std::string s) {
    std::string out;
    while (!s.empty()) {
        out += s.back();
        s.pop_back();
        std::ranges::reverse(s);
    }
    return out;
}

bool qualifies(std::string_view x, const ends::Board& board, const std::vector<std::pair<int,char>>& loc) {
    bool matched = false;
    for (int r = 0; r < 13; ++r) {
        int correct = 0;
        for (auto [i,c] : loc) correct += x[(board.index[i]+r)%13] == c;
        matched |= correct >= 4;
    }
    if (!matched) return false;
    std::string actual;
    std::array<int,128> index{};
    index.fill(-100);
    for (auto [i,c] : loc) {
        actual += c;
        index[static_cast<unsigned char>(c)] = i;
    }
    auto filter = [&](std::string s) {
        std::erase_if(s,[&](char c) { return actual.find(c) == std::string::npos; });
        return s;
    };
    for (int d : {1,2}) {
        bool yes = false;
        for (int i = d; i < 13; ++i)
            yes |= index[x[i]]-index[x[i-d]] == d;
        if (!yes) return false;
    }
    std::string signs;
    for (char c : x) if (signs.find(c) == signs.npos) signs += c;
    return filter(edge_order(signs)) == actual && edge_order(filter(signs)) == actual;
}

ends::Counts direct(const std::string& x, const ends::Board& board, int h, int z) {
    ends::Counts out{};
    std::string alphabet = "AEKMN";
    for (auto a : alphabet) for (auto b : alphabet) if (b>a) for (auto c : alphabet) if (c>b)
        for (auto i : board.capitals) for (auto j : board.capitals) if (i!=j)
            for (auto k : board.capitals) if (k!=i && k!=j) {
                std::vector<std::pair<int,char>> loc{{i,a},{j,b},{k,c},{h,'['},{z,'z'}};
                std::ranges::sort(loc);
                if (!qualifies(x,board,loc)) continue;
                int low = 16, high = 0;
                bool actual = true, possible = true;
                for (auto [slot,letter] : loc) {
                    low = std::min(low,slot%17);
                    high = std::max(high,slot%17);
                    if (!uppercase(letter)) continue;
                    auto pos = std::ranges::find(board.target,slot)-board.target.begin();
                    actual &= pos < 3 && letter == "AME"[pos];
                    possible &= pos < 3 && std::ranges::count(x,letter)==(pos==2 ? 1 : 2);
                }
                for (auto result : {&out.unrestricted,&out.narrow}) {
                    if (result == &out.narrow && high-low >= 5) continue;
                    ++result->total;
                    result->actual += actual;
                    result->possible += possible;
                }
            }
    return out;
}

}

int main() {
    auto x = read_pattern("z13").symbols;
    ends::Board board(read_pattern("z32").symbols);
    for (int h : board.others) for (int z : board.others) if (h!=z) {
        ends::Lookup lookup(board,h,z);
        assert(direct(x,board,h,z) == lookup.score(ends::encode(x)));
    }
    std::mt19937 engine(31415926);
    ends::Lookup lookup(board,board.left,board.right);
    for (int i = 0; i < 180; ++i) {
        std::ranges::shuffle(x,engine);
        if (i%2 == 0) {
            auto h = x.find('[');
            auto distance = board.index[board.right]-board.index[board.left];
            std::swap(x[x.find('z')],x[(h+distance)%13]);
        }
        assert(direct(x,board,board.left,board.right) == lookup.score(ends::encode(x)));
    }
}
