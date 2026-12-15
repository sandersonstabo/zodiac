#include "load.hpp"
#include "transfer.hpp"
#include <iostream>

using namespace separators;

struct Totals {
    Weight all{}, direct{}, base{}, valid{};
    std::array<Weight,3> linked{};

    void add(Result value, Weight n) {
        all += n;
        if (value.direct) direct += n;
        if (value.cycles) base += n;
        if (value.cycles && value.direct) valid += n;
        for (unsigned i = value.changes; i < linked.size(); ++i) linked[i] += n;
    }

    void emit(std::string_view population, std::string_view mode) const {
        std::cout << population << '\t' << mode << '\t' << render(all) << '\t' << render(direct)
                  << '\t' << render(base) << '\t' << render(valid);
        for (auto n : linked) std::cout << '\t' << render(n);
        std::cout << '\n';
    }
};

int main(int argc,char** argv) {
    if (argc != 2) return 2;
    std::cout << "model\tmode\tall\tdirect_pair\tbase_cycle\tbase_and_direct\tjoint0\tjoint1\tjoint2\n";
    Transfer full(shortened(false)), framed(shortened(true),12);
    for (auto const& sample : populations(argv[1])) {
        Totals free, frame;
        join(sample,[&](std::string const& text,Weight n) {
            Result a = full.evaluate(text), b = framed.evaluate(text);
            if (!a.direct || b.direct != (text[0]=='D' && text[5]=='I' && text[6]=='A'))
                throw std::logic_error("Incorrect direct projection");
            if (b.changes == 0 || (!b.direct && b.changes < 3))
                throw std::logic_error("Incorrect frame projection");
            free.add(a,n);
            frame.add(b,n);
        });
        if (free.all != weight(sample,observed) || frame.all != free.all)
            throw std::logic_error("Inconsistent cohort");
        free.emit(sample.name,"free");
        frame.emit(sample.name,"framed");
    }
    return std::cout ? 0 : 2;
}
