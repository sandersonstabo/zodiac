import Zodiac.Terms.Blocks

namespace Zodiac.Terms

open Rotation Runs Counting Window Inverse
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}

def rawExample := "SGSINCHESFSOOCOLONERADIANSBADILG".toList
def padExample := "SGXINCHESFSSOCOZERORADIANSBADILG".toList

theorem rawProof : passes true rawExample 'L' := by decide +kernel

def smoothed (y : Word) (a : Char) :=
  copiesAgree y ∧ y ⊆ Partial.alphabet ∧ a ∈ Partial.alphabet ∧
  (signs.map (fromY y a)).Nodup ∧ atPos y 8 = atPos y 0 ∧ a = atPos y 30 ∧
  cycles (small true) y ∧ cycles (large true) y ∧
  ∀ b ∈ (distinctSigns.map (fromY y a)).eraseDups,
    (distinctSigns.map (fromY y a)).count b ≤ sharedSize true b

theorem smoothedProof : smoothed padExample 'L' := by
  unfold smoothed copiesAgree cycles
  decide +kernel

theorem padded (extend : Bool) : signature true extend padExample 'L' := by
  obtain ⟨rep,alpha,y,nd,e,mark,p,q,seen⟩ := smoothedProof
  refine ⟨rep,alpha,y,nd,e,fun _ => mark,p,q,?_⟩
  intro b
  by_cases h : b ∈ distinctSigns.map (fromY padExample 'L')
  · exact seen b (List.mem_eraseDups.mpr h)
  rw [List.count_eq_zero_of_not_mem h]
  exact Nat.zero_le _

theorem tight : Tight := by
  intro pad extend
  cases pad
  · refine ⟨inferred rawExample 'L',rawExample,19,3,"ONE","SIX",⟨?_,?_⟩,?_⟩
    · exact (Inverse.decode ..).mpr ⟨_,lift rawProof false extend (fun _ => rfl),rfl⟩
    · unfold position; decide +kernel
    decide +kernel
  refine ⟨inferred padExample 'L',padExample,19,3,"ZERO","SIX",⟨?_,?_⟩,?_⟩
  · exact (Inverse.decode ..).mpr ⟨_,padded extend,rfl⟩
  · unfold position; decide +kernel
  decide +kernel

end Zodiac.Terms
