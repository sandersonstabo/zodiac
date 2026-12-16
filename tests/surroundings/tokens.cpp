#include "../../src/surroundings/tokens.hpp"
#include <cassert>
#include <cmath>
#include <random>

using namespace surroundings;

bool accepts(std::string const& t,Run m) {
    for (size_t i=0;i<t.size();++i) if (!(m[i]&letter(t[i]))) return false;
    return true;
}

unsigned changed(std::string t,Run m) {
    unsigned n=0;
    for (char& x:t) {
        auto original=x;
        for (char c='A';c<='Z';++c) if (c!=original) {
            x=c;
            n+=accepts(t,m);
        }
        x=original;
    }
    return n;
}

void compare(Weight w,Weight u) {
    auto close=[](double a,double b) {return std::abs(a-b)<1e-12*(1+std::abs(a));};
    assert(close(w.book,u.book));
    assert(close(w.writer,u.writer));
    assert(close(w.typoBook,u.typoBook));
    assert(close(w.typoWriter,u.typoWriter));
}

Weight reference(Run r) {
    std::array<std::string,5> words={"A","B","AB","BA","AAB"};
    std::array<double,5> book={.4,.1,.2,.3,0},local={.2,.1,0,.2,.5};
    Weight total{},scale{};
    auto enumerate=[&](auto& self,std::string const& t,double b,double w)->void {
        if (t.size()==r.size()) {
            bool keep=accepts(t,r);
            auto count=changed(t,r);
            total.add({b*keep,w*keep,b*count,w*count});
            scale.add({b,w,0.,0.});
            return;
        }
        for (unsigned j=0;j<words.size();++j) if (t.size()+words[j].size()<=r.size())
            self(self,t+words[j],b*book[j],w*(.75*book[j]+.25*local[j]));
    };
    enumerate(enumerate,"",1.,1.);
    return total.normalized(scale);
}

void toy() {
    Sources data({{"A",4},{"B",1},{"AB",2},{"BA",3}},{{"A",2},{"B",1},{"BA",2},{"AAB",5}});
    Registry registry;
    std::array<Bits,5> row{};
    std::array<Bits,6> masks={letter('A'),letter('B'),letter('A')|letter('B'),alphabet,letter('Z'),alphabet^letter('A')};
    std::mt19937 rng(19486);
    for (unsigned trial=0;trial<150;++trial) {
        for (auto& x:row) x=masks[rng()%masks.size()];
        registry.label(row);
    }
    registry.close();
    Distribution model(data);
    model.evaluate(registry);
    for (Id id=0;id<registry.size();++id) compare(model.segment(id),reference(registry[id]));
}

void multiple() {
    spacing::Frequencies books,writer;
    std::mt19937 rng(36529);
    Registry registry;
    std::array<Bits,6> row{};
    for (unsigned i=0;i<500;++i) {
        std::string s(6,' ');
        for (auto& c:s) c=char('A'+rng()%26);
        books[s]=rng()%100+1;
        writer[s]=rng()%7;
        for (auto& x:row) x=(rng()&alphabet)|1u;
        registry.label(row);
    }
    Sources source(books,writer);
    Inventory tokens(source,6);
    tokens.prepare(registry);
    for (auto id:registry.width(6)) {
        auto r=registry[id];
        Frequency brute{};
        for (auto const& [s,n]:source.words[6]) {
            brute.exact+=n*accepts(s,r);
            brute.changed+=n*changed(s,r);
        }
        assert(tokens.measure(r)==brute);
    }
}

int main() {
    toy();
    multiple();
}
