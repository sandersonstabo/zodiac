#include "words.hpp"
#include "controls.hpp"
#include "hits.hpp"
#include <fstream>

int main(int argc,char** argv) {
    using namespace diagonal;
    if (argc!=3) throw std::invalid_argument("Expected historical tables and output directory");
    verify();
    auto x=read_pattern("z13").symbols,y=read_pattern("z32").symbols;
    auto out=std::string(argv[2])+"/";
    std::ofstream pairs(out+"pairs.tsv");
    analyze(y,out);
    control(x,y,argv[1],out);
    evaluate(x,y,argv[1],pairs);
    pairs.close();
    if (!pairs) throw std::runtime_error("Writing results failed");
}
