import Zodiac.Diagnosis.Coverage
import Zodiac.Diagnosis.Cut
import Zodiac.Exempt.Rules

namespace Zodiac.Diagnosis

open Rotation Controls Overlap

set_option maxRecDepth 32768
set_option maxHeartbeats 108000000
set_option synthInstance.maxSize 2048

variable {α : Type} [DecidableEq α] {k : Key α} {u v w x y z : Word} {i j n : Nat} {a b c : Char}

def loose (d : Code) (i j : Nat) :=
  (decide (d = .first) && i == 112 && 216 ≤ j && j ≤ 218) || (decide (d = .printed) && i == 52 && j == 178)

def forced (d : Code) := (pairs d).filter (fun p => !(loose d p.1 p.2))

def agree (d : Code) (u v : Word) (k : Key Char) :=
  u.map k = u.map (decode d) ∧ v.map k = v.map (decode d)

def Robust : Prop :=
  (forced .first).length = 3 ∧ (forced .second).length = 37 ∧
  (forced .printed).length = 2 ∧
  ∀ d i j, selected d i j → loose d i j = false →
    ∀ y, window d j ⊆ y → ∀ k, agree d (sample d i) y k → ¬ joint (sample d i) y k

def Attained : Prop :=
  ∀ d i j, selected d i j → loose d i j = true →
    ∃ z, excision (window d j) z ∧ ∃ y, y.Perm z ∧ joint (sample d i) y (decode d)

def Exact : Prop :=
  ∀ d i j, selected d i j →
    8 < (sample d i).eraseDups.length ∧
    ((∃ y, y.Perm (window d j) ∧ joint (sample d i) y (decode d)) ↔
      d = .first ∧ i = 112 ∧ 216 ≤ j ∧ j ≤ 218) ∧
    ((∃ z, excision (window d j) z ∧ ∃ y, y.Perm z ∧ joint (sample d i) y (decode d)) ↔
      loose d i j = true)

def witnesses : Code → List (Char × Char)
  | .first => [('B','%')]
  | .second => [('4','|'),('R','^'),('K','l'),('d','7'),('K','O'),('G','('),('.','9'),('B','c')]
  | .printed => [(')','W')]

def block (d : Code) (x y : Word) (p : Char × Char) :=
  p.1 ≠ p.2 ∧ p.1 ∈ x ∧ p.2 ∈ x ++ y ∧ decode d p.1 = decode d p.2 ∧
    List.IsInfix [p.1,p.1] (retain [p.1,p.2] x)

instance (d : Code) (x y : Word) (p : Char × Char) : Decidable (block d x y p) := by
  unfold block
  infer_instance

end Zodiac.Diagnosis
