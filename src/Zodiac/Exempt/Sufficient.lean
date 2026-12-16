import Zodiac.Exempt.Model

namespace Zodiac.Exempt

open Rotation Runs Window Inverse
open Whole (reading)
open Connected (rotates)

set_option maxRecDepth 32768
set_option maxHeartbeats 96000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {l : Links} {u v w x y z e : Word} {i j n : Nat} {a b c : Char}

def keep (l : Links) (s : Char) :=
  !((l.left && s == 'N') || (l.circle && s == '0'))

theorem filtered (m : a ∉ additional l y) (w : Word) :
    project (model l y) a w = (project (model (free l.last) y) a w).filter (keep l) := by
  rw [project,project,List.filter_filter]
  apply List.filter_congr
  intro c _
  by_cases s : c = 'N'
  · subst c
    by_cases h : l.left
    · have n : value y 'L' ≠ a := fun p => m (by simp [additional,h,p])
      simp [model,keep,h,n]
    simp [model,keep,h,free]
  by_cases t : c = '0'
  · subst c
    by_cases h : l.circle
    · have n : value y 'P' ≠ a := fun p => m (by simp [additional,h,p])
      simp [model,keep,h,n]
    simp [model,keep,h,free]
  have n : keep l c = true := by
    rw [keep,beq_eq_false_iff_ne.mpr s,beq_eq_false_iff_ne.mpr t]
    simp
  rw [n,Bool.true_and]
  by_cases j : c = 'K'
  · subst c
    rfl
  unfold model
  split <;> first | contradiction | rfl

theorem realizes (u : reading y) (l : Links) : permitted (model l y) (minimum l y) := by
  intro a n
  rw [minimum,List.mem_eraseDups,List.mem_append,not_or] at n
  rw [rotates,filtered n.2,filtered n.2]
  exact filter_common _ (basic u _ n.1)

theorem enough (u : reading y) (p : minimum l y ⊆ e) : permitted (model l y) e :=
  fun a n => realizes u l a (fun b => n (p b))

theorem classification : Classification := by
  intro y u l e
  constructor
  · rintro ⟨k,h,f⟩
    exact required h f
  exact fun p => ⟨_,supplies u l,enough u p⟩

end Zodiac.Exempt
