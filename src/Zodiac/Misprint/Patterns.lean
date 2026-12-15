import Zodiac.Misprint.Statements

namespace Zodiac.Misprint

def options (p : Placement) (a n m e : Nat) : Prop :=
  a ∈ [1,12] ∧ n ∈ [3,11] ∧ m ∈ [8,13] ∧
    (e = 17+p.2 ∨ (e = 7 ∧ (p.2 = 11 ∨ p.2 = 12)))

def pattern (p : Placement) (is : List Nat) : Prop :=
  ∃ a n m e, options p a n m e ∧ is.Perm [a,n,m,e]

def Within (f : Copy) (k : Key Char) : Prop :=
  ∀ i ∈ short ++ long, f i ∈ z13 ++ z32 ∧ k (f i) ∈ "ABCDEFGHIJKLMNOPQRSTUVWXYZ".toList

def CompletePatterns : Prop :=
  (∀ p, layout p → ∀ f k, Correct f k p → (mistakes f).length = 4 →
    possible p ∧ pattern p (mistakes f)) ∧
  (∀ p, possible p → ∀ a n m e, options p a n m e →
    ∃ f k, Correct f k p ∧ Within f k ∧ (mistakes f).Perm [a,n,m,e])

def Consistency : Prop :=
  ∀ p, layout p → ∀ f k, Correct f k p → (mistakes f).length = 4 →
    (f (17+p.2) = '0' ∨
     (f (17+p.2) = original (17+p.2) ∧ f 7 = original (17+p.2)))

end Zodiac.Misprint
