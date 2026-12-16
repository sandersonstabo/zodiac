#include "../../src/emission/channel.hpp"

#include <cassert>
#include <map>
#include <random>

using namespace emission::channel;

linkage::Model sample(std::mt19937& rng,unsigned span,bool flat) {
    linkage::Model m(4,span);
    for (auto& row:m.probabilities) {
        for (auto& x:row) x=flat?1:1+rng()%57;
        for (size_t t=0;t<row.size();t+=4) {
            double sum=std::accumulate(row.begin()+t,row.begin()+t+4,0.);
            for (unsigned a=0;a<4;++a) row[t+a]/=sum;
        }
    }
    m.validate();
    return m;
}

std::map<Text,std::vector<Score>> collect(Group const& group,Bounds const& model) {
    std::map<Text,std::vector<Score>> cases;
    for (auto const& q:group.cases) {
        unsigned d=q.costs=="-"?0:q.costs.size();
        for (unsigned i=0;i<linkage::cells(4,d);++i) {
            unsigned s=i;
            Text raw=q.shortText+q.longText,stock=q.stock;
            Text fixed;
            for (char c:q.shortText) if (c<'a') fixed+=c;
            bool valid=true;
            for (unsigned j=0;j<d;++j) {
                unsigned a=s%4;
                char v='a'+j,letter='A'+a;
                s/=4;
                stock[a]-=q.costs[j]-'0';
                if (stock[a]<'0') valid=false;
                if (q.shortText.find(v)!=Text::npos) {
                    if (fixed.find(letter)!=Text::npos) valid=false;
                    fixed+=letter;
                }
                std::replace(raw.begin(),raw.end(),v,letter);
            }
            if (!valid) continue;
            auto value=[&](Text const& text) {
                auto b=q.shortText.size();
                return model.score(text.substr(0,b))+model.score(text.substr(b));
            };
            std::vector<Score> contributions{value(raw)};
            for (size_t k=0;k<raw.size();++k) for (char c='A';c<='D';++c) {
                if (c==raw[k]) continue;
                auto changed=raw;
                changed[k]=c;
                contributions.push_back(value(changed));
            }
            cases[raw]=std::move(contributions);
        }
    }
    return cases;
}

void check(Group const& group,Bounds const& model,Scale const& weights,unsigned k) {
    Mixture main(group,model,weights,k);
    main.solve();
    auto all=collect(group,model);
    Score peak=floorScore;
    for (auto const& row:all) peak=std::max(peak,*std::max_element(row.second.begin(),row.second.end()));
    assert(peak==main.peak);
    std::vector<Contribution> wanted;
    for (auto const& [text,values]:all) {
        Contribution r{text};
        r.same=r.total=(values.size()-1)*weights(peak,values[0]);
        unsigned j=0;
        for (unsigned i=0;i<text.size();++i) for (char c='A';c<='D';++c) {
            if (c==text[i]) continue;
            Mass part=weights(peak,values[++j]);
            r.total+=part;
            if (part>r.largest) {
                r.largest=part;
                r.site=i+1;
                r.before=text[i];
                r.after=c;
            }
        }
        if (!main.seen.contains(text)) assert(r.total<=main.bound);
        wanted.push_back(r);
    }
    std::sort(wanted.begin(),wanted.end(),better);
    if (wanted.size()>k) wanted.resize(k);
    assert(main.top==wanted);
    if (main.seen.size()!=all.size()) assert(main.bound<main.top.back().total);
}

int main() {
    std::mt19937 rng(49689);
    Scale weights;
    for (Score delta=0;delta<=60*million;delta+=5821) {
        auto a=weights(0,-delta),b=weights(0,-delta-1);
        long double target=std::exp2(48.L-static_cast<long double>(delta)/million);
        assert(a>=b && std::abs(static_cast<long double>(a)-target)<1.1L);
    }
    Group group{"mixed",{{"Caba","BDdAeac","","11111","3322",0},
        {"Dbaa","aAbCbAB","","12","3231",0},
        {"CADA","DCCBAAA","","-","0000",1}}};
    Group lone{"single",{{"aa","CaBD","","1","1000",1}}};
    for (unsigned span=1;span<=5;++span) for (bool flat:{true,false}) {
        auto model=Bounds(sample(rng,span,flat));
        for (unsigned k:{1,8,41,1000}) check(group,model,weights,k);
        check(lone,model,weights,8);
    }
}
