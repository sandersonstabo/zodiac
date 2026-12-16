import Zodiac.Copied.Screen

namespace Zodiac.Copied

open Rotation Runs Window Inverse
open Forward (Near clean fill edits)
open Whole (phrase masks guess)
open Exempt (value)

set_option maxRecDepth 32768
set_option maxHeartbeats 90000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {m u v w x y z : Word} {i j n : Nat} {a b c : Char}

theorem batch0 : ∀ w ∈ ((Whole.references.drop 0).take 10), guarded w = true := by decide +kernel

theorem batch10 : ∀ w ∈ ((Whole.references.drop 10).take 10), guarded w = true := by decide +kernel

theorem batch20 : ∀ w ∈ ((Whole.references.drop 20).take 10), guarded w = true := by decide +kernel

theorem batch30 : ∀ w ∈ ((Whole.references.drop 30).take 10), guarded w = true := by decide +kernel

theorem batch40 : ∀ w ∈ ((Whole.references.drop 40).take 10), guarded w = true := by decide +kernel

theorem batch50 : ∀ w ∈ ((Whole.references.drop 50).take 10), guarded w = true := by decide +kernel

theorem batch60 : ∀ w ∈ ((Whole.references.drop 60).take 10), guarded w = true := by decide +kernel

theorem batch70 : ∀ w ∈ ((Whole.references.drop 70).take 10), guarded w = true := by decide +kernel

theorem batch80 : ∀ w ∈ ((Whole.references.drop 80).take 10), guarded w = true := by decide +kernel

theorem batch90 : ∀ w ∈ ((Whole.references.drop 90).take 8), guarded w = true := by decide +kernel

theorem checked : ∀ w ∈ Whole.references, guarded w = true := by
  have cuts : Whole.references =
      ((Whole.references.drop 0).take 10) ++
      ((Whole.references.drop 10).take 10) ++
      ((Whole.references.drop 20).take 10) ++
      ((Whole.references.drop 30).take 10) ++
      ((Whole.references.drop 40).take 10) ++
      ((Whole.references.drop 50).take 10) ++
      ((Whole.references.drop 60).take 10) ++
      ((Whole.references.drop 70).take 10) ++
      ((Whole.references.drop 80).take 10) ++
      ((Whole.references.drop 90).take 8) := by decide +kernel
  rw [cuts]
  simp only [List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨batch0,
    batch10⟩,
    batch20⟩,
    batch30⟩,
    batch40⟩,
    batch50⟩,
    batch60⟩,
    batch70⟩,
    batch80⟩,
    batch90⟩

end Zodiac.Copied
