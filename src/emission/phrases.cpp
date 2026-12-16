#include "groups.hpp"
#include "breaks.hpp"

#include <iomanip>
#include <iostream>
#include <memory>
#include <sstream>

namespace emission::phrases {
std::string solve(Group const& group,Reading a,Reading original,Reading restored,unsigned k,bool literal) {
    std::ostringstream res;
    res<<std::setprecision(13);
    std::vector<std::pair<Score,size_t>> priority;
    for (bool normalize:{false,true}) {
        if (normalize && literal) break;
        auto const& b=normalize?restored:original;
        Best best(k);
        priority.clear();
        auto len=(normalize?group.cases[0].canonical:group.cases[0].longText).size();
        for (size_t t=0;t<group.cases.size();++t) {
            Search work(group.cases[t],a,b,normalize,best);
            if (work.y.size()!=len || work.q.longText.size()!=group.cases[0].longText.size())
                throw std::invalid_argument("Group length mismatch");
            priority.emplace_back(work.upper,t);
        }
        std::sort(priority.rbegin(),priority.rend());
        for (auto [value,t]:priority) {
            if (value<best.threshold()) break;
            Search(group.cases[t],a,b,normalize,best).run();
        }
        if (best.top.empty()) throw std::logic_error("No reading");
        unsigned rank=0;
        for (auto const& p:best.top) {
            double sx=p.xscore/scale,sy=p.yscore/scale,actual=original.score(p.y)/scale;
            res<<group.id<<'\t'<<(normalize?"normalized":"literal")<<'\t'<<++rank
               <<'\t'<<p.x<<'\t'<<p.y<<'\t'<<p.canonical<<'\t'<<sx<<'\t'<<actual<<'\t'<<sy
               <<'\t'<<p.total/(scale*len)<<'\t'<<best.nodes<<'\t'<<best.leaves<<'\n';
        }
    }
    return res.str();
}

void main_run(char** v,bool literal,bool split) {
    auto all=groups(v[2]);
    auto span=std::stoi(v[4]);
    bool after=Text(v[5])=="after";
    if (((after || split) && span!=5) || (!after && !split && Text(v[5])!="reset"))
        throw std::invalid_argument("Unexpected starting condition");
    unsigned k=std::stoul(v[6]);
    std::unique_ptr<Bounds> a,b;
    std::unique_ptr<Breaks> marks;
    if (split) {
        marks=std::make_unique<Breaks>(v[1],v[3],v[8],v[5],!literal);
        if (marks->masks.size()!=all.size()) throw std::invalid_argument("Boundary group count");
        for (auto const& q:all) {
            marks->model(q.id,true).each(q.cases[0].shortText,[](auto&,View,bool){});
            marks->model(q.id,false).each(q.cases[0].longText,[](auto&,View,bool){});
            if (!literal) marks->model(q.id,false,true).each(q.cases[0].canonical,[](auto&,View,bool){});
        }
    } else if (after) {
        Training train(v[1],v[3]);
        a=std::make_unique<Bounds>(train.fitted(true));
        b=std::make_unique<Bounds>(train.fitted(false));
    } else a=std::make_unique<Bounds>(linkage::model(v[1],v[3],span));
    std::vector<std::string> answer(all.size());
    unsigned done=0;
    #pragma omp parallel for schedule(dynamic,1)
    for (unsigned i=0;i<all.size();++i) {
        auto const& q=all[i];
        answer[i]=marks?solve(q,marks->model(q.id,true),marks->model(q.id,false),marks->model(q.id,false,true),k,literal)
            :solve(q,*a,b?*b:*a,b?*b:*a,k,literal);
        #pragma omp critical
        if (++done%100==0 || all.size()<100) std::cerr<<all[i].id<<' '<<done<<" / "<<all.size()<<'\n';
    }
    std::cout<<"id\tspelling\trank\tx\ty\tscored\tx_log\ty_log\tscored_log\tjoint\tnodes\tleaves\n";
    for (auto const& s:answer) std::cout<<s;
}
}

int main(int argc,char** argv) {
    bool literal=(argc==8 || argc==9) && std::string_view(argv[7])=="literal";
    bool paired=argc==9 && std::string_view(argv[7])=="both";
    if (argc!=7 && !literal && !paired)
        throw std::invalid_argument("Expected inputs cases corpus span condition keep [literal [boundaries] | both boundaries]");
    emission::phrases::main_run(argv,literal,argc==9);
}
