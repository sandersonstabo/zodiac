#include "contest.hpp"

int main(int argc,char** argv) {
    using namespace turns;
    if (argc!=3) throw std::invalid_argument("Expected PG-19 tokens and writer documents");
    auto x=read_pattern("z13").symbols;
    auto table=std::make_unique<Plane>(x,read_pattern("z32").symbols);
    auto records=merge(catalog(*table,x));
    std::cerr<<records.size()<<" distinct texts\n";
    contest(records,argv[1],argv[2]);
}
