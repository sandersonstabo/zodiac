#include "../src/passages.hpp"

#include <cassert>

int main() {
    auto x = read_pattern("z13").symbols, y = read_pattern("z32").symbols;
    auto translate = [](std::string s) {
        for (auto& c : s) c = 'A' + c % 26;
        return s;
    };
    auto left = translate(x), right = translate(y);
    passages::Text mixed("mixed", " X  " + left + " " + right + "Y  ");
    assert(mixed.letters == "X" + left + right + "Y");
    assert(mixed.whole(1, 13));
    assert(!mixed.whole(14, 32));
    auto small = passages::scan({mixed}, x);
    auto large = passages::scan({mixed}, y);
    auto joined = passages::link(small, large);
    assert(std::ranges::any_of(joined, [](auto hit) {
        return hit.left.start == 1 && hit.left.size == 13 && hit.right.start == 14 &&
               hit.right.size == 32 && !hit.total;
    }));
    auto words = passages::link(small, passages::scan({mixed}, y, true));
    assert(!words.empty() && std::ranges::all_of(words, [](auto hit) {
        return hit.right.size == 33 && hit.right.whole && hit.total >= 1;
    }));
    passages::Text boundary("left", left.substr(1));
    passages::Text continuation("right", right);
    auto pair = std::vector{boundary, continuation};
    auto hits = passages::link(passages::scan(pair, x, true), passages::scan(pair, y, true));
    assert(hits.size() == 1 && hits.front().total == 1);
    auto pin = passages::Span{0, 5, 13, false};
    assert(pin.overlaps({0, 17, 32, true}));
    assert(!pin.overlaps({0, 18, 32, true}));
    assert(!pin.overlaps({1, 17, 32, true}));
}
