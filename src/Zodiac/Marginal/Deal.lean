import Zodiac.Marginal.Population

namespace Zodiac.Marginal.Coincidence

open Rotation Counting Distance

abbrev Slot := Char × Nat
abbrev Rack := Slot → Prop
abbrev Deal := List Slot

def draws (r : Rack) (n : Nat) (w : Deal) :=
  (∀ a ∈ w, r a) ∧ w.Nodup ∧ w.length = n

def starts (r : Rack) (t : Word) (n : Nat) (w : Deal) :=
  draws r (t.length+n) w ∧ (w.take t.length).map Prod.fst = t

def label (r : Rack) (a : Char) (s : Slot) := r s ∧ s.1 = a

def used (v : PairChoice) := short.map v.key

def free (c : Stock) (v : PairChoice) (a : Char) :=
  c a - (used v).count a

def remains (c : Stock) (v : PairChoice) (s : Slot) :=
  s.1 ∈ Partial.alphabet ∧ s.2 < free c v s.1

def ways (c : Stock) (v : PairChoice) :=
  (c v.right.b - 1) * (c v.right.a - 1) * (c v.left.b - 1)

def Unrestricted : Prop :=
  ∀ r : Rack, ∀ m n, Size r m → Size (draws r n) (falling m n)

def Prescribed : Prop :=
  ∀ r : Rack, ∀ m, ∀ c : Stock, ∀ t : Word, ∀ n, Size r m → t.Nodup →
    (∀ a ∈ t, Size (label r a) (c a)) →
    Size (starts r t n) ((t.map c).prod * falling (m-t.length) n)

def Odds : Prop :=
  ∀ c, adequate c → ∀ v, injective v →
    Size (draws (remains c v) 24) (falling (total c-8) 24) ∧
    Size (starts (remains c v) (triples v) 21) (ways c v * falling (total c-11) 21)

def Examples : Prop :=
  ∀ v, injective v → v.plain.take 5 = "OFTHE".toList →
    Size (draws (remains early v) 24) (110544 * falling 46 21) ∧
    Size (starts (remains early v) (triples v) 21) (54 * falling 46 21) ∧
    Size (draws (remains late v) 24) (205320 * falling 57 21) ∧
    Size (starts (remains late v) (triples v) 21) (75 * falling 57 21)

end Zodiac.Marginal.Coincidence
