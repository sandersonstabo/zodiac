import Zodiac.Connected.Statements
import Zodiac.Rotation.Exclusions

namespace Zodiac.Connected

open Rotation Runs Window Inverse
open Forward (Near)
open Whole (phrase reading)

set_option maxRecDepth 32768
set_option maxHeartbeats 94000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {u v w x y z : Word} {i j n : Nat} {a b c : Char}

def pivot (c : Char) := c = 'M' ∨ c = 'O'

instance (c : Char) : Decidable (pivot c) := by
  unfold pivot
  infer_instance

theorem located (p : pivot c) : z32.idxOf c < z32.length ∧ atPos z32 (z32.idxOf c) = c := by
  rcases p with rfl|rfl <;> decide +kernel

theorem separation (p : pivot c) : ∀ i ∈ signSites c, i < z32.length ∧
    let d := atPos z32 i
    d ≠ c ∧ d ∈ z32 ∧
    (List.IsInfix [c,c] (retain [c,d] z13) ∨ List.IsInfix [c,c] (retain [c,d] z32)) := by
  rcases p with rfl|rfl <;> decide +kernel

theorem character (k : Key Char) (h : i < z32.length) : atPos (z32.map k) i = k (atPos z32 i) := by
  simp [atPos,List.getD_eq_getElem?_getD,h]

theorem together (e : k b = k c) (r : rotates k (k c)) :
    Common (retain [c,b] z13) (retain [c,b] z32) := by
  have erase (t : Word) : retain [c,b] (project k (k c) t) = retain [c,b] t := by
    unfold retain project
    rw [List.filter_filter]
    apply List.filter_congr
    intro s _
    by_cases m : s ∈ [c,b]
    · have g : k s = k c := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at m
        rcases m with rfl|rfl
        · rfl
        exact e
      simp [m,g]
    simp [m]
  rw [← erase z13,← erase z32]
  exact filter_common _ r

theorem violates (p : pivot c) (f : hit (z32.map k) c = true) : ¬ rotates k (k c) := by
  intro r
  obtain ⟨i,m,h⟩ := List.any_eq_true.mp f
  obtain ⟨l,n,s,v⟩ := separation p i m
  have e := eq_of_beq h
  rw [character _ (located p).1,(located p).2,character _ l] at e
  apply n
  exact doubled (together e.symm r) v (.inr (by simp [retain,s]))

end Zodiac.Connected
