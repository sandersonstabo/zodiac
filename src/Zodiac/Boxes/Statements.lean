import Zodiac.Spacing.Statements

namespace Zodiac.Boxes

open Spacing

abbrev Cell := Letter × List Letter

def weight (t : Cell) : Counts :=
  ⟨if t.1 ∈ t.2 then 1 else 0, (t.2.filter (· != t.1)).length⟩

def ways (xs : List Cell) : Counts := (xs.map weight).foldr append ⟨1,0⟩

def misses : List Cell → List Nat
  | [] => []
  | t::ts => if t.1 ∈ t.2 then misses ts else t.2.length :: misses ts

def extra (xs : List Cell) := (xs.map fun t => t.2.length-1).sum

def predicted (xs : List Cell) : Counts :=
  match misses xs with
  | [] => ⟨1,extra xs⟩
  | [n] => ⟨0,n⟩
  | _::_::_ => ⟨0,0⟩

def Emission : Prop :=
  ∀ xs : List Cell, (∀ x ∈ xs, x.2.Nodup) → ways xs = predicted xs

def mass {α : Type} (space : List α) (w : α → Nat) (event : α → Bool) :=
  ((space.filter event).map w).sum

def Disjoint : Prop :=
  ∀ {α β : Type} (space : List α) (w : α → Nat) (boxes : List β) (allows : β → α → Bool),
    (∀ x ∈ space, (boxes.filter (fun b => allows b x)).length ≤ 1) →
    mass space w (fun x => boxes.any fun b => allows b x) =
      (boxes.map fun b => mass space w (allows b)).sum

def Gain : Prop :=
  ∀ (legal visible choices total : Rat), 0 < visible → 0 < total →
    (choices / total ≤ legal / visible ↔ choices * visible ≤ legal * total)

end Zodiac.Boxes
