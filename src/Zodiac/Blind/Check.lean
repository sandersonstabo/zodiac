import Zodiac.Blind.Optimal

namespace Zodiac.Blind

open Lapses

structure Witness where
  order : String
  charged : String

def fee (w : Witness) : Penalty := fun c => if w.charged.toList.contains c then 1 else 0

structure Pair where
  first : Witness
  second : Witness

structure Record where
  guess : Guess
  stay : Pair
  change : Pair

def ok (p : Guess) (edit : Bool) (letter : Char) (w : Witness) :=
  decide (w.order.toList.Perm (pool letter)) &&
    priced (rows p edit letter) (fee w) (pool letter) 0 w.order.toList

def validPair (p : Guess) (edit : Bool) (q : Pair) :=
  ok p edit (source p) q.first && ok p edit p.2 q.second

def checked (r : Record) :=
  validPair r.guess false r.stay && validPair r.guess true r.change

def minimum (p : Guess) (edit : Bool) (q : Pair) :=
  energy p edit q.first.order.toList q.second.order.toList

def improves (r : Record) :=
  decide (minimum r.guess true r.change < minimum r.guess false r.stay)

theorem valid (p : Guess) (b : Bool) (q : Pair) (v : validPair p b q = true) :
    Valid p q.first.order.toList q.second.order.toList ∧
      ∀ x y, Valid p x y → minimum p b q ≤ energy p b x y := by
  simp only [validPair,ok,Bool.and_eq_true,decide_eq_true_eq] at v
  refine ⟨⟨v.1.1,v.2.1⟩,?_⟩
  intro x y h
  exact Nat.add_le_add
    (optimal _ _ _ _ v.1.1 v.1.2 x h.1)
    (optimal _ _ _ _ v.2.1 v.2.2 y h.2)

theorem sound (r : Record) (ok : checked r = true) (avail : pool r.guess.2 ≠ []) :
    Improves r.guess ↔ improves r = true := by
  have stat := Bool.and_eq_true_iff.mp ok
  have x := valid _ _ _ stat.1
  have y := valid _ _ _ stat.2
  rw [improves,decide_eq_true_eq]
  constructor
  · rintro ⟨_,l,s,h,best⟩
    exact Nat.lt_of_le_of_lt (y.2 l s h) (best _ _ x.1)
  intro better
  exact ⟨avail,_,_,y.1,fun _ _ h => Nat.lt_of_lt_of_le better (x.2 _ _ h)⟩

end Zodiac.Blind
