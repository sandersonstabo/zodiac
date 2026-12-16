import Zodiac.Boxes.Statements

namespace Zodiac.Regions

abbrev Test (α : Type) := α → Bool
abbrev Cell (α : Type) := List (Test α)
abbrev Family (α : Type) := List (Cell α)

variable {α : Type}

def fits (x : α) (a : Cell α) := a.all fun p => p x

def present (x : α) (rows : Family α) := rows.any (fits x)

def copies (x : α) (rows : Family α) := (rows.filter (fits x)).length

def cut (a : Cell α) : Cell α → Family α
  | [] => []
  | p::ps => ((fun x => !p x)::a)::cut (p::a) ps

def difference (as : Family α) (b : Cell α) := as.flatMap fun a => cut a b

def strip (as bs : Family α) := bs.foldl difference as

def insert (as : Family α) (b : Cell α) := as ++ strip [b] as

def collect (rows : Family α) := rows.foldl insert []

def fresh (as bs : Family α) := strip (collect bs) as

def Outside : Prop :=
  ∀ {α : Type} (x : α) (a b : Cell α), copies x (cut a b) =
    if fits x a && !(fits x b) then 1 else 0

def Difference : Prop :=
  ∀ {α : Type} (x : α) (as bs : Family α), copies x (strip as bs) =
    if present x bs then 0 else copies x as

def Partition : Prop :=
  ∀ {α : Type} (x : α) (rows : Family α), copies x (collect rows) =
    if present x rows then 1 else 0

def First : Prop :=
  ∀ {α : Type} (x : α) (levels : List (Family α)) (i : Nat),
    copies x (fresh (levels.take i).flatten (levels[i]?.getD [])) =
      if levels.findIdx (present x) = i ∧ i < levels.length then 1 else 0

def Sum : Prop :=
  ∀ {α : Type} (space : List α) (weight : α → Nat) (rows : Family α),
    Boxes.mass space weight (fun x => present x rows) =
      ((collect rows).map fun a => Boxes.mass space weight (fun x => fits x a)).sum

end Zodiac.Regions
