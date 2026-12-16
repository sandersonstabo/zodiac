#include "phrases.hpp"
#include "boundary.hpp"

#include <iomanip>
#include <iostream>
#include <memory>
#include <sstream>

namespace emission::phrases {
struct Group {
    Text id;
    std::vector<Instance> cases;
};

std::vector<Group> groups(language::Path const& path) {
    std::ifstream f(path);
    Text line,id;
    std::vector<Group> result;
    std::getline(f,line);
    while (std::getline(f,line)) {
        std::istringstream in(line);
        Instance q;
        if (!(in>>id>>q.shortText>>q.longText>>q.canonical>>q.costs>>q.stock>>q.count))
            throw std::invalid_argument("Invalid placement table");
        if (result.empty() || result.back().id!=id) result.push_back({id,{}});
        result.back().cases.emplace_back(std::move(q));
    }
    if (result.empty()) throw std::invalid_argument("Expected placement groups");
    return result;
}

std::string solve(Group const& group,Bounds const& a,Bounds const& b,unsigned k) {
    std::ostringstream res;
    res<<std::setprecision(13);
    std::vector<std::pair<Score,size_t>> priority;
    for (bool normalize:{false,true}) {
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
            double sx=p.xscore/scale,sy=p.yscore/scale,actual=b.score(p.y)/scale;
            res<<group.id<<'\t'<<(normalize?"normalized":"literal")<<'\t'<<++rank
               <<'\t'<<p.x<<'\t'<<p.y<<'\t'<<p.canonical<<'\t'<<sx<<'\t'<<actual<<'\t'<<sy
               <<'\t'<<p.total/(scale*len)<<'\t'<<best.nodes<<'\t'<<best.leaves<<'\n';
        }
    }
    return res.str();
}

void main_run(char** v) {
    auto all=groups(v[2]);
    auto span=std::stoi(v[4]);
    bool after=Text(v[5])=="after";
    if ((after && span!=5) || (!after && Text(v[5])!="reset"))
        throw std::invalid_argument("Unexpected starting condition");
    unsigned k=std::stoul(v[6]);
    std::unique_ptr<Bounds> a,b;
    if (after) {
        Training train(v[1],v[3]);
        a=std::make_unique<Bounds>(train.fitted(true));
        b=std::make_unique<Bounds>(train.fitted(false));
    } else a=std::make_unique<Bounds>(linkage::model(v[1],v[3],span));
    std::vector<std::string> answer(all.size());
    unsigned done=0;
    #pragma omp parallel for schedule(dynamic,1)
    for (unsigned i=0;i<all.size();++i) {
        answer[i]=solve(all[i],*a,b?*b:*a,k);
        #pragma omp critical
        if (++done%100==0) std::cerr<<done<<" / "<<all.size()<<'\n';
    }
    std::cout<<"id\tspelling\trank\tx\ty\tscored\tx_log\ty_log\tscored_log\tjoint\tnodes\tleaves\n";
    for (auto const& s:answer) std::cout<<s;
}
}

int main(int argc,char** argv) {
    if (argc!=7) throw std::invalid_argument("Expected inputs cases corpus span condition keep");
    emission::phrases::main_run(argv);
}
