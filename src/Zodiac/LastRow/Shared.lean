import Zodiac.LastRow.Classification

namespace Zodiac.LastRow

open Rotation Grammar
open Inverse (atPos)

set_option maxRecDepth 32768
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 4096

variable {v w x y z t : Word} {a b c d : Char} {k : Key Char} {f g : Bool} {i j n : Nat}

def Printed : Prop :=
  ∀ w, source w → ∀ f g (k : Key Char), (tape f g).map k = w ++ suffix →
    ¬ spins z32 k

def Both : Prop :=
  ∀ w, source w → ∀ f g (k : Key Char), (tape f g).map k = w ++ suffix →
    ∀ x y, x.Perm z13 → y.Perm z32 → ¬ Overlap.joint x y k

theorem printed : Printed := by
  intro u hw p q l h hs
  obtain ⟨rfl,rfl,m⟩ := (classification u hw p q).mp ⟨l,h⟩
  have ok : spins (top false ++ bottom false) l := hs
  have n : 1 < (top false).count 'O' := by decide
  have pos (i : Nat) := congrArg (fun v : Word => atPos v i) h
  rcases m with rfl | rfl
  · exact external ok (by decide : '%' ∉ top false) (by decide) n
      ((show l 'O' = 'R' from pos 5).trans (show l '%' = 'R' from pos 25).symm)
  exact external ok (by decide : 'F' ∉ top false) (by decide) n
    ((show l 'O' = 'A' from pos 5).trans (show l 'F' = 'A' from pos 29).symm)

theorem both : Both := by
  intro u hw p q l h x y hx hy j
  obtain ⟨rfl,rfl,m⟩ := (classification u hw p q).mp ⟨l,h⟩
  have twice : 1 < x.count 'A' := by rw [hx.count_eq]; decide
  have forbid (b : Char) (out : b ∉ z13) (m : b ∈ z32) : l 'A' ≠ l b :=
    fun eq => Nat.not_lt_of_le (Retention.unaccompanied j
      (out ∘ hx.mem_iff.mp) (hy.mem_iff.mpr m) eq) twice
  have pos (i : Nat) := congrArg (fun v : Word => atPos v i) h
  rcases m with rfl | rfl
  · exact forbid 'T' (by decide) (by decide) ((show l 'A' = 'I' from pos 8).trans
      (show l 'T' = 'I' from pos 15).symm)
  exact forbid '9' (by decide) (by decide) ((show l 'A' = 'A' from pos 8).trans
    (show l '9' = 'A' from pos 1).symm)

end Zodiac.LastRow
