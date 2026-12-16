import Zodiac.Alternatives.Lead

namespace Zodiac.Alternatives

open Rotation Runs Counting Window Inverse Terms
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

variable {m : Shape}

def costBound (m : Shape) := if m ∈ further then 2 else 1
def Optimal : Prop :=
  close.Nodup ∧ further.Nodup ∧ (close ++ further).Nodup ∧ close.length = 21 ∧ further.length = 3 ∧
  ∀ extend m, (∃ n, arises extend m n) ↔
    m ∈ close ++ further ∧ arises extend m (costBound m) ∧ ∀ n, arises extend m n → costBound m ≤ n

theorem noZero : ¬ arises extend m 0 := by
  rintro ⟨d,x,y,z,h,a,b,zero⟩
  have mem := allCases d h a b
  obtain ⟨⟨cy,start,f⟩,⟨cz,_,g⟩⟩ := eachSide h
  have eq : y = z := by
    apply List.ext_getElem (cy.1.trans cz.1.symm)
    intro i hi hj
    rw [← Inverse.atIndex hi,← Inverse.atIndex hj]
    apply Classical.byContradiction
    intro no
    have yes : i ∈ (List.range 32).filter (fun t => atPos y t != atPos z t) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (by rw [← cy.1]; exact hi),bne_iff_ne.mpr no⟩
    rw [List.length_eq_zero_iff.mp zero] at yes
    exact List.not_mem_nil yes
  subst z
  have first := firstLetter mem a cy start
  have earlyGap := f (0,25) (by decide +kernel)
  have lateGap := g (0,25) (by decide +kernel)
  dsimp only at earlyGap lateGap
  rw [first] at earlyGap lateGap
  have lt := grows mem
  omega

theorem optimal : Optimal := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,rfl,rfl,?_⟩
  intro ext m
  constructor
  · intro possible
    have mem := (joint ext m).mp possible
    refine ⟨mem,?_,?_⟩
    · unfold costBound
      split
      · exact (forties _ m ‹_›).2
      exact driftIff.mp (attains ((List.mem_append.mp mem).resolve_right ‹_›))
    intro n ok
    have ne : n ≠ 0 := by rintro rfl; exact noZero ok
    unfold costBound
    split
    · rename_i far
      have n1 : n ≠ 1 := by
        rintro rfl
        exact (forties ext m far).1 (driftIff.mpr ok)
      omega
    omega
  exact fun h => ⟨_,h.2.1⟩

end Zodiac.Alternatives
