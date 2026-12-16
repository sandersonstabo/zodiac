import Zodiac.Exempt.Statements
import Zodiac.Connected.Sharp

namespace Zodiac.Exempt

open Rotation Runs Window Inverse
open Whole (reading)
open Connected (rotates)

set_option maxRecDepth 32768
set_option maxHeartbeats 96000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {l : Links} {u v w x y z e : Word} {i j n : Nat} {a b c : Char}

def free (b : Bool) : Links := ⟨false,false,b⟩

def verifies (w : Word) :=
  ∀ b ∈ [false,true], ∀ a ∈ Partial.alphabet, a ∉ base w → Connected.verified (model (free b) w) a

instance (w : Word) : Decidable (verifies w) := by
  unfold verifies
  infer_instance

theorem batch0 : ∀ y ∈ ((Whole.rows.flatten.drop 0).take 6), verifies y := by decide +kernel

theorem batch6 : ∀ y ∈ ((Whole.rows.flatten.drop 6).take 6), verifies y := by decide +kernel

theorem batch12 : ∀ y ∈ ((Whole.rows.flatten.drop 12).take 6), verifies y := by decide +kernel

theorem batch18 : ∀ y ∈ ((Whole.rows.flatten.drop 18).take 6), verifies y := by decide +kernel

theorem batch24 : ∀ y ∈ ((Whole.rows.flatten.drop 24).take 6), verifies y := by decide +kernel

theorem batch30 : ∀ y ∈ ((Whole.rows.flatten.drop 30).take 6), verifies y := by decide +kernel

theorem batch36 : ∀ y ∈ ((Whole.rows.flatten.drop 36).take 6), verifies y := by decide +kernel

theorem batch42 : ∀ y ∈ ((Whole.rows.flatten.drop 42).take 6), verifies y := by decide +kernel

theorem batch48 : ∀ y ∈ ((Whole.rows.flatten.drop 48).take 6), verifies y := by decide +kernel

theorem batch54 : ∀ y ∈ ((Whole.rows.flatten.drop 54).take 6), verifies y := by decide +kernel

theorem batch60 : ∀ y ∈ ((Whole.rows.flatten.drop 60).take 6), verifies y := by decide +kernel

theorem batch66 : ∀ y ∈ ((Whole.rows.flatten.drop 66).take 6), verifies y := by decide +kernel

theorem batch72 : ∀ y ∈ ((Whole.rows.flatten.drop 72).take 6), verifies y := by decide +kernel

theorem batch78 : ∀ y ∈ ((Whole.rows.flatten.drop 78).take 6), verifies y := by decide +kernel

theorem batch84 : ∀ y ∈ ((Whole.rows.flatten.drop 84).take 6), verifies y := by decide +kernel

theorem batch90 : ∀ y ∈ ((Whole.rows.flatten.drop 90).take 6), verifies y := by decide +kernel

theorem batch96 : ∀ y ∈ ((Whole.rows.flatten.drop 96).take 6), verifies y := by decide +kernel

theorem batch102 : ∀ y ∈ ((Whole.rows.flatten.drop 102).take 6), verifies y := by decide +kernel

theorem batch108 : ∀ y ∈ ((Whole.rows.flatten.drop 108).take 6), verifies y := by decide +kernel

theorem batch114 : ∀ y ∈ ((Whole.rows.flatten.drop 114).take 4), verifies y := by decide +kernel

theorem verified : ∀ y ∈ Whole.rows.flatten, verifies y := by
  have cuts : Whole.rows.flatten =
      ((Whole.rows.flatten.drop 0).take 6) ++
      ((Whole.rows.flatten.drop 6).take 6) ++
      ((Whole.rows.flatten.drop 12).take 6) ++
      ((Whole.rows.flatten.drop 18).take 6) ++
      ((Whole.rows.flatten.drop 24).take 6) ++
      ((Whole.rows.flatten.drop 30).take 6) ++
      ((Whole.rows.flatten.drop 36).take 6) ++
      ((Whole.rows.flatten.drop 42).take 6) ++
      ((Whole.rows.flatten.drop 48).take 6) ++
      ((Whole.rows.flatten.drop 54).take 6) ++
      ((Whole.rows.flatten.drop 60).take 6) ++
      ((Whole.rows.flatten.drop 66).take 6) ++
      ((Whole.rows.flatten.drop 72).take 6) ++
      ((Whole.rows.flatten.drop 78).take 6) ++
      ((Whole.rows.flatten.drop 84).take 6) ++
      ((Whole.rows.flatten.drop 90).take 6) ++
      ((Whole.rows.flatten.drop 96).take 6) ++
      ((Whole.rows.flatten.drop 102).take 6) ++
      ((Whole.rows.flatten.drop 108).take 6) ++
      ((Whole.rows.flatten.drop 114).take 4) := by decide +kernel
  rw [cuts]
  simp only [List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨batch0,
    batch6⟩,
    batch12⟩,
    batch18⟩,
    batch24⟩,
    batch30⟩,
    batch36⟩,
    batch42⟩,
    batch48⟩,
    batch54⟩,
    batch60⟩,
    batch66⟩,
    batch72⟩,
    batch78⟩,
    batch84⟩,
    batch90⟩,
    batch96⟩,
    batch102⟩,
    batch108⟩,
    batch114⟩

end Zodiac.Exempt
