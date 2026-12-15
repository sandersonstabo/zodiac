import Zodiac.Statements

namespace Zodiac.Rotation

abbrev Word := List Char

def copies (cycle : Word) (n : Nat) := (List.replicate n cycle).flatten

def Fragment (cycle word : Word) : Prop :=
  ∃ n, List.IsInfix word (copies cycle n)

def Common (left right : Word) : Prop :=
  ∃ cycle, cycle.Nodup ∧ Fragment cycle left ∧ Fragment cycle right

def retain (signs text : Word) := text.filter (fun c => signs.contains c)

def project {α : Type} [DecidableEq α] (k : Key α) (a : α) (text : Word) :=
  text.filter fun c => decide (k c = a)

def Cycling {α : Type} [DecidableEq α] (k : Key α) : Prop :=
  ∀ a, Common (project k a z13) (project k a z32)

def TwoExclusions : Prop :=
  ∀ {α : Type} [DecidableEq α] (key : Key α), Cycling key →
    key 'N' = key '[' → key 'N' ≠ key 'M' ∧ key 'N' ≠ key 'z'

def IsolatedCircle : Prop :=
  ∀ {α : Type} [DecidableEq α] (key : Key α), Cycling key →
    ∀ c ∈ z13 ++ z32, key c = key '0' → c = '0'

def SmallNClass : Prop :=
  ∀ {α : Type} [DecidableEq α] (key : Key α), Cycling key →
    (project key (key 'N') (z13 ++ z32).eraseDups).length ≤ 3

def Solo {α : Type} [DecidableEq α] (k : Key α) : Prop :=
  ∀ a, ∃ cycle, cycle.Nodup ∧ Fragment cycle (project k a z13)

def ObeysTriples {α : Type} (k : Key α) : Prop :=
  k 'N' = k '[' → k 'N' ≠ k 'M' ∧ k 'N' ≠ k 'z'

def Extendable {α : Type} [DecidableEq α] (k : Key α) : Prop :=
  ∃ other : Key α, (∀ c ∈ z13, other c = k c) ∧ Cycling other

def ExtensionCriterion : Prop :=
  ∀ k : Key (Fin 26), Extendable k ↔ Solo k ∧ ObeysTriples k

end Zodiac.Rotation
