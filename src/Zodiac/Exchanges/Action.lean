import Zodiac.Exchanges.Totals

namespace Zodiac.Exchanges

open Rotation Runs Counting Window Inverse Terms
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}
open Alternatives

variable {z : Word} {m : Shape}

def flip {α : Type} [DecidableEq α] (a b c : α) := if c = a then b else if c = b then a else c
def swapSign (r t : Nat) := flip (atPos z32 r) (atPos z32 t)
def move (r t : Nat) (y : Word) := (List.range 32).map fun i => atPos y (flip r t i)
def blockSigns (w : Word) (i : Nat) := (z32.drop i).take w.length

def invariant (m : Shape) (r t : Nat) :=
  let f := swapSign r t
  let u := blockSigns (m.2.2.1.toList ++ angle) m.1
  let v := blockSigns (m.2.2.2.toList ++ distance) m.2.1
  let q := partialKey (form m) 'O'
  r < 32 ∧ t < 32 ∧
  (∀ i ∈ List.range 32, f (atPos z32 i) = atPos z32 (flip r t i)) ∧
  (∀ c ∈ z13 ++ "CLPW".toList, f c = c) ∧
  (distinctSigns.map f).Perm distinctSigns ∧ u.map f = u ∧ v.map f = v ∧
  ∀ d ∈ pairs, f (atPos z32 d.1) = atPos z32 d.1 ∧
    (((interval d.1 d.2).map f).Perm (interval d.1 d.2) ∨
      (d = (5,13) ∧ q ≠ ' ' ∧ early q = 1 ∧ late q = 1))

instance (m : Shape) (r t : Nat) : Decidable (invariant m r t) := by
  unfold invariant
  infer_instance

theorem table : ∀ m ∈ Alternatives.close, ∀ r ∈ slots m, ∀ t ∈ slots m, invariant m r t := by
  decide +kernel

theorem flipped {α : Type} [DecidableEq α] (d e u : α) :
    flip e d (flip d e u) = u := by
  by_cases h : u = d
  · simp [flip,h]
  by_cases g : u = e
  · subst u
    simp [flip,h,Ne.symm h]
  simp [flip,g,h]

theorem flipLt (a : r < 32) (b : t < 32) (hi : i < 32) : flip r t i < 32 := by
  unfold flip
  split <;> first | assumption | split <;> assumption

theorem moveAt (y : Word) (r t : Nat) (hi : i < 32) :
    atPos (move r t y) i = atPos y (flip r t i) := by
  have h : i < (List.range 32).length := by simpa
  have b : i < (move r t y).length := by simpa [move]
  unfold move at b ⊢
  rw [Inverse.atIndex b,List.getElem_map,List.getElem_range]

theorem moved (h : invariant m r t) (k : Key Char) :
    move r t (z32.map k) = z32.map (k ∘ swapSign r t) := by
  have a : (move r t (z32.map k)).length = 32 := by simp [move]
  have b := (markOrder (k ∘ swapSign r t)).1
  apply List.ext_getElem (a.trans b.symm)
  intro i hi hj
  have n : i < 32 := by omega
  rw [← Inverse.atIndex hi,← Inverse.atIndex hj,moveAt _ _ _ n,onBoard (flipLt h.1 h.2.1 n),
    onBoard n,Function.comp_apply,h.2.2.1 i (List.mem_range.mpr n)]

theorem back (y : Word) (n : y.length = 32) (a : r < 32) (b : t < 32) : move t r (move r t y) = y := by
  have eq : (move t r (move r t y)).length = y.length := by simp [move,n]
  apply List.ext_getElem eq
  intro i hi hj
  have lt : i < 32 := by omega
  rw [← Inverse.atIndex hi,← Inverse.atIndex hj,moveAt _ _ _ lt,moveAt _ _ _ (flipLt b a lt),flipped]

end Zodiac.Exchanges
