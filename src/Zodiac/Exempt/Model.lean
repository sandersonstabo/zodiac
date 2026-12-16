import Zodiac.Exempt.Rows
import Zodiac.Exempt.Necessary
import Zodiac.Inverse.Recover

namespace Zodiac.Exempt

open Rotation Runs Window Inverse
open Whole (reading)
open Connected (rotates)

set_option maxRecDepth 32768
set_option maxHeartbeats 96000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {l : Links} {u v w x y z e : Word} {i j n : Nat} {a b c : Char}

open Whole (spelled literalTable rows)

theorem inTable (u : reading y) : y ∈ rows.flatten := by
  rw [← literalTable]
  exact spelled.mpr u

theorem alphabet : ∀ y ∈ rows.flatten, y ⊆ Partial.alphabet := by decide +kernel

theorem supplies (u : reading y) (l : Links) : accepts l y (model l y) := by
  refine ⟨?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · refine Eq.trans ?_ (original u.1 'B')
    apply List.map_congr_left
    intro s m
    have out : ∀ c ∈ z32, c ≠ 'N' ∧ c ≠ '0' ∧ c ≠ 'K' := by decide +kernel
    obtain ⟨d,n,g⟩ := out _ m
    unfold model
    split <;> first | contradiction | simp [fromY,d,n,g,value]
  · change (if l.left then value y 'L' else 'B') = value y 'L'
    rw [ite_eq_left h]
  · change (if l.circle then value y 'P' else 'J') = value y 'P'
    rw [ite_eq_left h]
  · change (if l.last then value y 'W' else 'K') = value y 'W'
    rw [ite_eq_left h]

theorem typed (u : reading y) : alphabetic (model l y) := by
  have t (c : Char) (h : c ∈ z32) : model l y c ∈ Partial.alphabet := by
    apply alphabet y (inTable u)
    rw [← (supplies u l).1]
    exact List.mem_map_of_mem h
  have q : ∀ s ∈ z13 ++ z32, s ∈ z32 ∨ s = 'N' ∨ s = '0' ∨ s = 'K' := by decide +kernel
  intro c m
  rcases q c m with g|rfl|rfl|rfl
  · exact t c g
  · change (if l.left then value y 'L' else 'B') ∈ Partial.alphabet
    split
    · exact t 'L' (by decide +kernel)
    decide +kernel
  · change (if l.circle then value y 'P' else 'J') ∈ Partial.alphabet
    split
    · exact t 'P' (by decide +kernel)
    decide +kernel
  change (if l.last then value y 'W' else 'K') ∈ Partial.alphabet
  split
  · exact t 'W' (by decide +kernel)
  decide +kernel

theorem basic (u : reading y) (b : Bool) (m : a ∉ base y) : rotates (model (free b) y) a := by
  by_cases g : a ∈ Partial.alphabet
  · obtain ⟨r,s,t⟩ := verified y (inTable u) b (by cases b <;> decide +kernel) a g m
    exact ⟨_,r,⟨4,s⟩,⟨4,t⟩⟩
  have q (w : Word) (s : w ⊆ z13 ++ z32) : project (model (free b) y) a w = [] := by
    rw [project,List.filter_eq_nil_iff]
    intro d r
    have no : model (free b) y d ≠ a := fun eq => g (eq ▸ typed u d (s r))
    simp [no]
  rw [rotates,q z13 (by simp),q z32 (by simp)]
  exact ⟨[],.nil,⟨0,by decide +kernel⟩,⟨0,by decide +kernel⟩⟩

end Zodiac.Exempt
