#pragma once

#include "tokens.hpp"
#include <iostream>
#include <iomanip>

namespace surroundings {
inline void print(Weight t,unsigned n) {
    std::cout<<'\t'<<t.book<<'\t'<<.5*(t.book+t.typoBook/(25*n))
             <<'\t'<<t.writer<<'\t'<<.5*(t.writer+t.typoWriter/(25*n));
}

}
