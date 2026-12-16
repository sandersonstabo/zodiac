import Zodiac.Projection.Criterion
import Zodiac.Terms.Certificates

namespace Zodiac.Projection

open Rotation Runs Counting Window Inverse Terms
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 58000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char}

def altered (pad extend : Bool) (x u v : Word) :=
  (∃ y r t, simultaneous pad extend x y ∧ position y u r ∧ position y v t ∧ apart u v r t) ∧
  ¬ admits pad extend true x

def unitAt (left : Bool) := if left then angle else distance

def adds (pad extend side : Bool) (i : Nat) :=
  i < (unitAt side).length ∧
  ∃ x, ∃ b ∈ Partial.alphabet, b ≠ atPos (unitAt side) i ∧
    altered pad extend x (if side then angle.set i b else angle)
      (if side then distance else distance.set i b)

def FourSites : Prop :=
  ∀ pad extend side i, adds pad extend side i ↔
    (if side then i = 2 else i = 1 ∨ i = 2 ∨ i = 3)

def Crossings : Prop :=
  ∀ pad extend x y t i b, i < distance.length → simultaneous pad extend x y →
    position y (distance.set i b) t →
      ('C' ∈ x → i = 2 ∨ (i = 1 ∧ t = 7 ∧ atPos x 7 = 'C') ∨
        (i = 3 ∧ t = 26 ∧ atPos x 3 = 'C')) ∧
      ('H' ∈ x → i = 3 ∨ (i = 2 ∧
        (t = 6 ∧ atPos x 7 = 'H' ∨ t = 23 ∧ atPos x 1 = 'H')))

def exceptAt (w : Word) (i t : Nat) :=
  t+w.length ≤ 32 ∧ ∀ j ∈ List.range w.length,
    i ≠ j → atPos w j ∈ band false (atPos z32 (t+j))

instance (w : Word) (i t : Nat) : Decidable (exceptAt w i t) := by
  unfold exceptAt
  infer_instance

def compatible (w : Word) (i : Nat) :=
  (List.range 33).filter fun t => decide (exceptAt w i t)

theorem unchanged (j : Nat) (ok : j < w.length) (ne : i ≠ j) :
    atPos (w.set i b) j = atPos w j := by
  rw [Inverse.atIndex (by simpa using ok : j < (w.set i b).length),List.getElem_set_ne ne,
    Inverse.atIndex ok]

theorem wild (s : simultaneous pad extend x y) (h : position y (w.set i b) t) :
    t ∈ compatible w i := by
  have inside := h.1
  rw [List.length_set] at inside
  obtain ⟨_,marks⟩ := of_decide_eq_true (List.mem_filter.mp (locate s h)).2
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true ⟨inside,?_⟩⟩
  intro j hj ne
  have mark := marks j (by simpa using hj)
  rw [unchanged j (List.mem_range.mp hj) ne] at mark
  have sub : ∀ c ∈ z32, band extend c ⊆ band false c := by cases extend <;> decide +kernel
  have len : t+j < z32.length := by
    have := List.mem_range.mp hj
    change t+j < 32
    omega
  exact sub _ (by rw [Inverse.atIndex len];exact List.getElem_mem len) mark

end Zodiac.Projection
