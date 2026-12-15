import Zodiac.Search.Statements

namespace Zodiac.Mixture

open Search

abbrev Model (α : Type) := α → Nat → Rat

def average {α : Type} (a b : Model α) : Model α := fun w i => (a w i + b w i) / 2

def path {α : Type} (a b : Model α) (w : α) (i : Nat) :=
  (product a w i + product b w i) / 2

def update {α : Type} (a b : Model α) : Model α := fun w i =>
  let x := product a w i
  let y := product b w i
  if x + y = 0 then 0 else (x * a w i + y * b w i) / (x + y)

def Bayes : Prop :=
  ∀ {α : Type} (a b : Model α), Admissible a → Admissible b →
    Admissible (update a b) ∧ ∀ w n, product (update a b) w n = path a b w n

def Retention : Prop :=
  ∀ {α : Type} (a b : Model α), Admissible a → Admissible b →
    Admissible (average a b) ∧ ∀ w n,
    product a w n ≤ 2 * product (update a b) w n ∧
    product b w n ≤ 2 * product (update a b) w n ∧
    product a w n ≤ 2^n * product (average a b) w n ∧
    product b w n ≤ 2^n * product (average a b) w n

def adjusted (neural writer base : Rat) :=
  let yes := neural * writer / base
  let no := (1-neural) * (1-writer) / (1-base)
  yes / (yes+no)

def Failure : Prop :=
  ∀ ε : Rat, 0 < ε → ε < 1 → adjusted (1-ε) (1-ε) (1-ε*ε*ε) < ε

end Zodiac.Mixture
