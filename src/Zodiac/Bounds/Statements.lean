import Zodiac.Spacing.Statements

namespace Zodiac.Bounds

open Spacing

def Encloses (x u : Counts) :=
  x.exactWays ≤ u.exactWays ∧ score 1 x ≤ score 1 u

def token (largest nearby : Nat) : Counts := ⟨largest, nearby - largest⟩

def Arc : Prop :=
  ∀ (x : Counts) (a b : Nat), x.exactWays ≤ a → x.exactWays + x.oneWay ≤ b →
    Encloses x (token a b)

def product (terms : List Counts) := terms.foldr append ⟨1,0⟩
def total (terms : List Counts) := terms.foldr add ⟨0,0⟩

def Compose : Prop :=
  ∀ x y u v : Counts, Encloses x u → Encloses y v → Encloses (append x y) (append u v)

inductive Together {α : Type} (r : α → α → Prop) : List α → List α → Prop where
  | nil : Together r [] []
  | cons {a b xs ys} : r a b → Together r xs ys → Together r (a::xs) (b::ys)

def Paths : Prop :=
  ∀ sources limits : List (List Counts), Together (Together Encloses) sources limits →
    Encloses (total (sources.map product)) (total (limits.map product))

def Floor : Prop :=
  ∀ (x u : Counts) (k p q : Nat), Encloses x u → 0 < k →
    (p ≤ x.exactWays → p ≤ u.exactWays) ∧ (q ≤ score k x → q ≤ score k u)

def Wide : Prop :=
  ∀ (x u : Counts) (k : Nat), Encloses x u →
    score (k+1) x ≤ k*u.exactWays + score 1 u

end Zodiac.Bounds
