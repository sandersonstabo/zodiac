#include "channel.hpp"

#include <iostream>

namespace emission::channel {
Text table(Group const& q,Bounds const& model,Scale const& weights,unsigned count) {
    Mixture search(q,model,weights,count);
    search.solve();
    std::ostringstream output;
    unsigned rank=0;
    for (auto const& row:search.top) {
        output<<q.id<<'\t'<<++rank<<'\t'<<row.text.substr(0,search.boundary)<<'\t'
              <<row.text.substr(search.boundary)<<'\t'<<search.peak<<'\t'<<row.total<<'\t'<<row.same
              <<'\t'<<row.largest<<'\t'<<row.site<<'\t'<<row.before<<'\t'<<row.after<<'\t'<<search.bound
              <<'\t'<<search.seen.size()<<'\t'<<search.rounds<<'\t'<<search.generated<<'\t'
              <<search.nodes<<'\t'<<search.leaves<<'\n';
    }
    return output.str();
}

void run(char** v) {
    auto all=groups(v[2]);
    Bounds model(linkage::model(v[1],v[3],std::stoi(v[4])));
    auto k=std::stoul(v[5]);
    Scale weights;
    std::vector<Text> rows(all.size());
    unsigned done=0;
    #pragma omp parallel for schedule(dynamic,1)
    for (size_t j=0;j<all.size();++j) {
        rows[j]=table(all[j],model,weights,k);
        #pragma omp critical
        if (++done%50==0) std::cerr<<done<<" / "<<all.size()<<'\n';
    }
    std::cout<<"id\trank\tx\ty\tcenter\ttotal\tsame\tbest_mass\tsite\tbefore\tafter\tbound\tseen\trounds\tgenerated\tnodes\tleaves\n";
    for (auto const& row:rows) std::cout<<row;
}
}

int main(int argc,char** argv) {
    if (argc!=6) throw std::invalid_argument("Expected inputs groups source span keep");
    emission::channel::run(argv);
}
