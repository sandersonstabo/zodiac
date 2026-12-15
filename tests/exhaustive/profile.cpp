#include "../../src/exhaustive/profile.hpp"
#include <cassert>
using namespace exhaustive;

int main() {
    Letters cap{};
    cap[0] = 2;
    for (int i = 1; i <= 6; ++i) cap[i] = 1;
    Sequence trial{};
    assert(!encrypt("ABCDEFGHIJKLM",cap,trial));
    assert(encrypt("ABCDAGAEAFCEA",cap,trial) == 8);
    assert(encode(trial) == "ABCDEFAGEHCGA");
    assert(hidden("ABCDAGAEAFCEA",encode(trial),5) == "...D.G...F...");
    auto target = labels("AENz0K0M0[NAM");
    for (int i = 0; i < width; ++i) trial[i] = target[i] - 'A';
    assert(multiplicities(trial) && spaced(trial));
    std::swap(trial[4],trial[5]);
    assert(multiplicities(trial) && !spaced(trial));
    trial[1] = trial[4];
    assert(!multiplicities(trial));
}
