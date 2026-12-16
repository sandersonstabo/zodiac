#include "../../src/typos/paths.hpp"
#include "../../src/turns/subsets.hpp"
#include <cassert>
#include <random>

int main() {
    using namespace typos;
    for (std::string const text:{"","A","AZ","AXXA","ZAZA","ALPHA","IAMNOTONLYMAN"}) {
        std::multiset<std::pair<Op,std::string>> expect,got;
        for (size_t start=0;start<=text.size();++start) {
            auto pre=text.substr(0,start),post=text.substr(start);
            for (char c='A';c<='Z';++c) {
                expect.emplace(Op::insert,pre+c+post);
                if (!post.empty() && c!=post[0]) expect.emplace(Op::substitute,pre+c+post.substr(1));
            }
            if (!post.empty()) expect.emplace(Op::erase,pre+post.substr(1));
            if (post.size()>1 && post[0]!=post[1])
                expect.emplace(Op::swap,pre+post[1]+post[0]+post.substr(2));
        }
        steps(text,0,[&](std::string const& value,Op op,unsigned) {got.emplace(op,value);});
        assert(expect==got);
    }
    auto list=blocks("SIX",false,true);
    std::map<std::string,unsigned> side;
    for (auto const& b:list) if (numbers[b.index]=="SIX") assert(side.emplace(b.text,b.areas).second);
    assert(side.at("SIXXSIX")==unsigned(number|unit));
    assert(side.at("SISXIX")==across);
    assert(side.at("SISIX")==number);
    assert(side.at("SIXIX")==unit);
    auto x=read_pattern("z13").symbols,y=read_pattern("z32").symbols;
    auto readings=nearby(x,"IAMNOTONLYMAN");
    std::set<std::string> types;
    for (auto const& item:readings) {
        assert(item.distance==2);
        assert(item.paths.size()==(item.text.starts_with("AI")?2:1));
        types.insert(item.text);
    }
    assert((types==std::set<std::string>{"AAMNOTONOYMAN","IAMNOTONOYMIN","AIMNOTONOYMAN"}));
    auto options=nearby(x,"ALFREDENEUMAN");
    Index index(options);
    std::mt19937 gen(41938);
    for (unsigned trial=0;trial<1000;++trial) {
        auto source=options[gen()%options.size()].key;
        Key key{};
        for (char c:y) key[c]=source[c];
        for (char c:common) if (gen()%2) key[c]=0;
        if (gen()%3==0) key[common[gen()%5]]='A'+gen()%26;
        std::vector<unsigned> expect;
        for (unsigned j=0;j<options.size();++j) {
            Key k=key;
            if (assign(k,x,options[j].text)) expect.push_back(j);
        }
        assert(index.lookup(key)==expect);
    }
    auto r=blocks("RADIANS",false,false),i=blocks("INCHES",false,false);
    auto places=positions(y,r,false),other=positions(y,i,false);
    Index shortIndex(readings);
    unsigned matches=0;
    for (auto const& a:places) for (auto const& b:other) {
        join(x,y,readings,shortIndex,a,b,false,[&](unsigned j,Placed const& left,Placed const& right,unsigned fee){
            assert(readings[j].text=="AIMNOTONOYMAN");
            auto k=readings[j].key;
            for (auto item:{left,right}) {
                auto text=item.block->text;
                assert(assign(k,y.substr(item.start,text.size()),text));
            }
            unsigned value=0;
            for (auto const& c:turns::projection(turns::fill(k,x,y),x,y).cycles) value+=turns::shortest(c);
            assert(std::min(6u,value)==fee);
            assert(fee>=5);
            ++matches;
        });
    }
    assert(matches==72);
}
