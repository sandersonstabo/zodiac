#include "inventory.hpp"

#include <iostream>

namespace units {
void emit(std::ostream& out, Layout const& layout, Census const& counts, std::string_view rule) {
    for (unsigned a = 0; a <= capacity; ++a) {
        for (unsigned b = 0; b <= capacity; ++b) {
            auto n = counts.lengths[a][b];
            if (n) out << rule << "\tcounts\t" << a << '\t' << b << '\t' << n << '\n';
        }
    }
    for (unsigned o = 0; o < 2; ++o) {
        Quantity total = 0, sum = 0;
        for (unsigned i = 0; i < layout.positions[o].size(); ++i) {
            auto const& item = layout.positions[o][i];
            auto n = counts.offsets[o][i];
            total += n;
            out << rule << (o ? "\treverse\t" : "\tforward\t") << item.first+1 << '\t'
                << item.second+1 << '\t' << n << '\n';
        }
        for (unsigned a = 0; a <= capacity; ++a)
            for (unsigned b = 0; b <= capacity; ++b) sum += (o ? b : a)*counts.lengths[a][b];
        if (total != sum) throw std::logic_error("Inconsistent exposure counts");
    }
}
}

int main() {
    units::Tables index(units::actual());
    units::Population space(index);
    auto plain = space.direct();
    auto cyclic = space.rotation();
    if (plain.total() != 208827064576 || cyclic.total() != 128970316800)
        throw std::runtime_error("Population does not match independent totals");
    std::cout << "rule\tmeasure\ta\tb\treadings\n";
    units::emit(std::cout,index.layout,plain,"direct");
    units::emit(std::cout,index.layout,cyclic,"rotation");
    return std::cout ? 0 : 2;
}
