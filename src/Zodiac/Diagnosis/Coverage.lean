import Zodiac.Diagnosis.Statements
import Zodiac.Controls.Coverage

namespace Zodiac.Diagnosis

open Rotation Controls Overlap

set_option maxRecDepth 32768
set_option maxHeartbeats 108000000
set_option synthInstance.maxSize 2048

variable {α : Type} [DecidableEq α] {k : Key α} {u v w x y z : Word} {i j n : Nat} {a b c : Char}

theorem listPair (d : Code) (i j : Nat) : (i,j) ∈ pairs d ↔ selected d i j := by
  have lower (n m t : Nat) : n < m-t ↔ n+(t+1) ≤ m := by omega
  simp [pairs,smallStarts,candidates,separate,selected,lower]
  grind

theorem options (y z : Word) : z ∈ removals y ↔ excision y z := by
  simp only [removals,List.mem_cons,List.mem_filterMap, List.mem_range,excision]
  constructor
  · rintro (eq|⟨i,h,g⟩)
    · exact Or.inl eq
    right
    rw [dite_eq_left h] at g
    split at g
    · exact ⟨i,h,by assumption,(Option.some.inj g).symm⟩
    contradiction
  rintro (rfl|⟨i,h,g,rfl⟩)
  · exact Or.inl rfl
  exact .inr ⟨i,h,by simp [h,g]⟩

def locations : Code → List (Nat × Nat)
  | .first => [(112,197), (112,216), (112,217), (112,218), (113,197), (113,239)]
  | .second => [(32,277), (32,278), (74,277), (74,278), (74,279), (74,280), (75,277),
      (75,278), (75,279), (75,280), (76,277), (76,278), (76,279), (76,280),
      (77,277), (77,278), (77,279), (77,280), (78,272), (78,275), (78,276),
      (148,272), (148,275), (148,276), (148,277), (148,278), (148,279), (149,280),
      (150,272), (150,275), (150,276), (150,277), (150,278), (150,279), (151,280),
      (220,272), (225,277)]
  | .printed => [(52,178), (286,178), (287,178)]

theorem found (d : Code) : pairs d = locations d := by cases d <;> decide +kernel

theorem coverage : Diagnosis.Coverage := by
  unfold Diagnosis.Coverage
  rw [found,found,found]
  refine ⟨rfl,rfl,rfl,?_⟩
  exact listPair

end Zodiac.Diagnosis
