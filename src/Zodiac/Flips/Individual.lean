import Zodiac.Flips.Physical

namespace Zodiac.Flips

open Rotation Grammar LastRow
open Inverse (atPos)

set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 4096

variable {w u v t r : Word} {x y : Char} {k : Key Char} {i j n : Nat} {b : Bool}

def safe (w : Word) :=
  1 ≤ w.length ∧ (atPos w 0 = 'R' ∨ atPos w 0 = 'S' →
    2 ≤ w.length ∧ atPos w 1 ≠ 'R' ∧ atPos w 1 ≠ 'S')

instance (w : Word) : Decidable (safe w) := by unfold safe; infer_instance

theorem valid : ∀ w ∈ tokens, ∀ f : Bool, safe (orient f w) := by
  decide +kernel

theorem firstLetters (k : Key Char) (w : Word) (h : w.length = 17)
    (a b c : Bool) (r : z32.map k = w ++ last a b c) :
    (atPos w 0 = 'R' ∧ atPos w 1 = 'S') ∨ (atPos w 0 = 'S' ∧ atPos w 1 = 'R') := by
  have e : atPos w 0 = atPos (last a b c) 8 := by
    have h1 : atPos (z32.map k) 0 = atPos (z32.map k) 25 := rfl
    rw [r,before (by omega),after (by omega),h] at h1
    exact h1
  have d : atPos w 1 = atPos (last a b c) 14 := by
    have h1 : atPos (z32.map k) 1 = atPos (z32.map k) 31 := rfl
    rw [r,before (by omega),after (by omega),h] at h1
    exact h1
  rw [e,d]
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem individual : Individual := by
  intro u hu f a b c v len k h
  have i := firstLetters k _ len a b c h
  obtain ⟨l,s⟩ := valid u hu f
  rw [before (show 0 < (orient f u).length by omega)] at i
  have j := s (i.imp And.left And.left)
  rw [before (show 1 < (orient f u).length by omega)] at i
  exact i.elim (fun hx => j.2.2 hx.2) fun hx => j.2.1 hx.2

end Zodiac.Flips
