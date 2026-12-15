#include "../../src/reversal/edits.hpp"
#include <cassert>

using namespace reversal;
using Representation = std::set<std::pair<std::string,std::string>>;

Representation brute(std::string const& w, Pattern const& rule) {
    Representation found;
    auto add = [&](std::string const& word, char old, char next) {
        if (rule.matches(word)) found.emplace(word,old == next ? "" : std::string{old,next});
    };
    if (w.size() == 14) {
        for (unsigned i = 0; i < 14; ++i) add(w.substr(0,i)+w.substr(i+1),w[i],'-');
    } else {
        for (unsigned i = 0; i < 13; ++i) for (char c = 'A'; c <= 'Z'; ++c) {
            if (w.size() == 13) add(w.substr(0,i)+c+w.substr(i+1),w[i],c);
            else add(w.substr(0,i)+c+w.substr(i),'-',c);
        }
    }
    return found;
}

void compare(Orders const& orders, Index const& search, Edit edit, std::string const& word) {
    std::vector<Representation> actual(trials);
    search.each(word,[&](unsigned i, Repair const& item) {
        item.expand(edit,[&](auto const& w, char a, char b) {
            actual[i].emplace(w,a == b ? "" : std::string{a,b});
        });
    });
    for (unsigned i = 0; i < trials; ++i) {
        auto expected = brute(word,Pattern(orders.sample[i].signs));
        assert(expected == actual[i]);
        if (!expected.empty()) {
            assert(feasibility(word) != Feasibility::too_far);
            if (edit == Edit::remove) assert(feasibility(word) == Feasibility::exact);
        }
    }
}

int main() {
    Orders orders("AENz0K0M0[NAM");
    for (auto edit : {Edit::insert,Edit::replace,Edit::remove}) {
        Index search(orders,edit);
        for (std::string w : {"ALFREDENEUMAN","ABCDEFGHIJKLM","ABCDEFEGEHCAG","ANANANABANANA","ABBAACCABCABC"}) {
            for (unsigned pos : {0u,4u,11u,12u}) {
                auto copy = w;
                if (edit == Edit::insert) copy.erase(pos,1);
                else if (edit == Edit::remove) copy.insert(pos == 12 ? 13 : pos,1,'A');
                else if (pos != 11) copy[pos] = 'R';
                compare(orders,search,edit,copy);
            }
        }
    }
    AlphabetChanges observed;
    observed.record("PARADICE","PARADISE");
    observed.record("FORREST","FOR-EST");
    assert(observed.accepts('S','C') && !observed.accepts('C','S'));
    assert(observed.accepts('-','R') && !observed.accepts('R','-'));
}
