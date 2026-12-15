#include "../src/reading.hpp"
#include "../src/fit.hpp"

#include <cassert>

int main() {
    Reading reading("012345", "ABCDEF");
    reading.edit(1, "B-CD", "BIXD");
    reading.edit(4, "EF", "-F");
    auto f = reading.window(0, 6);
    assert(f.conventional == "ABIXDF" && f.aligned == "ABXDEF" && f.edits == 3);
    assert(reading.window(2, 4).conventional == "XDF");
    assert(reading.window(1, 2).conventional == "BIX");
    assert(in_order("ABCDEFG", {4, 5, 0, 3, 1, 2, 6}) == "EFADBCG");
    Repeats fit("ACACABA");
    assert(fit.changes("XZXZXOX") == 0);
    assert(fit.changes("YZXZXOX") == 1);
    assert(fit.changes("YZXWFOX") == 3);
    assert(fit.with_gap("YZXZXOXQ") == 2);
    assert(fit.with_gap("XZXZOX") == 1);
    assert(fit.with_gap("XZXZQXOX") == 1);
    for (std::string code : {"z408", "z340"}) {
        auto full = read_solution(code);
        for (int width : {13, 32}) {
            for (size_t i = 0; i + width <= full.size(); ++i) {
                auto x = full.window(i, width);
                auto repeats = Repeats(x.cipher);
                assert(repeats.changes(x.literal) == 0);
                assert(repeats.with_gap(x.conventional) <= x.edits);
                assert((repeats.changes(x.aligned) == 0) == Pattern(x.cipher).matches(x.aligned));
            }
        }
    }
}
