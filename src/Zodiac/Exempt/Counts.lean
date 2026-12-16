import Zodiac.Exempt.Totals

namespace Zodiac.Exempt

open Rotation Runs Window Inverse
open Whole (reading)
open Connected (rotates)

set_option maxRecDepth 32768
set_option maxHeartbeats 96000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {l : Links} {u v w x y z e : Word} {i j n : Nat} {a b c : Char}

open Whole (rows literalCount literalTable spellings spelled)

theorem checked : ∀ y ∈ rows.flatten, accurate y := by decide +kernel

theorem numerical (u : reading y) (l : Links) :
    (minimum l y).Nodup ∧ (minimum l y).length = predicted y l ∧ (if l.circle then 2 else 1) ≤ (minimum l y).length := by
  have q := (checked _ (inTable u)).2
  obtain ⟨a,b,w⟩ := l
  exact q ⟨a,b,false⟩ (by cases a <;> cases b <;> decide +kernel)

theorem additive : Additive := fun _ u l =>
  ⟨(checked _ (inTable u)).1,(numerical u l).2.1⟩

theorem lower : Lower := by
  intro y u l p
  simpa [p] using (numerical u l).2.2

theorem lowerForEveryKey (u : reading y) (p : l.circle = true)
    (h : accepts l y k) (f : permitted k e) : 2 ≤ e.length := by
  have n : (minimum l y).Nodup := (numerical u l).1
  exact Nat.le_trans (lower _ u l p) (n.length_le_of_subset (required h f))

theorem census : Census := by
  refine ⟨spellings,literalCount.2,fun _ => spelled,?_⟩
  rw [literalTable]
  decide +kernel

end Zodiac.Exempt
