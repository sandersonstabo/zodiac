import Zodiac.Regions.First
import Zodiac.Regions.Carve

namespace Zodiac.Regions

variable {α β : Type}

abbrev Row (α β : Type) := Cell α × β

def visible (x : α) (rows : List (Row α β)) :=
  (rows.filter (fun r => fits x r.1)).map Prod.snd

inductive Divide (label : α → β) : Cell α → List (Row α β) → Prop
  | done {a b} (same : ∀ x, fits x a → label x = b) : Divide label a [(a,b)]
  | skip {a} (empty : ∀ x, ¬fits x a) : Divide label a []
  | branch {a p u v} (yes : Divide label (p::a) u)
      (no : Divide label ((fun x => !p x)::a) v) : Divide label a (u ++ v)

def Unique : Prop :=
  ∀ {α β : Type} (label : α → β) (a : Cell α) (rows : List (Row α β)), Divide label a rows →
    ∀ x, visible x rows = if fits x a then [label x] else []

def signature (tests : List (Test α)) (x : α) := tests.map (fun p => p x)

def Distinguish : Prop :=
  ∀ {α : Type} (tests : List (Test α)) (a : Cell α),
    ∃ rows, Divide (signature tests) a rows

def Tagged : Prop :=
  ∀ {α β : Type} (space : List α) (w : α → Nat) (label : α → β)
    (a : Cell α) (rows : List (Row α β)), Divide label a rows → ∀ criterion : β → Bool,
    Boxes.mass space w (fun x => fits x a && criterion (label x)) =
      (rows.map fun r => Boxes.mass space w (fun x => fits x r.1 && criterion r.2)).sum

end Zodiac.Regions
