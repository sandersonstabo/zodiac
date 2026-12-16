import Zodiac.Symmetry.Statements

namespace Zodiac.Swap

open Rotation Orders Counting

def collision (k : Key Char) := k 'N' = k '[' ∧ k 'N' = k 'K'

def Changed (s : Word) (P : Key Char → Prop) (w : Word) :=
  Draw s P w ∧ ¬Draw (s.map Symmetry.flip) P w

def Lost (s : Word) (w : Word) := Changed s Shared w

def Criterion : Prop :=
  ∀ s : Word, same s z13 → ∀ w : Word,
    Lost s w ↔ Draw s (fun k => Shared k ∧ collision k) w

def Count : Prop :=
  ∀ s : Word, same s z13 → Size (Lost s) 198057600

def Retained : Prop :=
  ∀ s : Word, same s z13 →
    Size (fun w => Draw s Panel.Eligible w ∧ Draw (s.map Symmetry.flip) Panel.Eligible w) 22968350650

def Units : Prop :=
  ∀ s : Word, same s z13 →
    Size (Changed s Panel.Eligible) 54960558 ∧
    Size (fun w => Changed s Panel.Eligible w ∧ Lost s w) 34604384 ∧
    Size (fun w => Changed s Panel.Eligible w ∧ ¬Lost s w) 20356174

end Zodiac.Swap
