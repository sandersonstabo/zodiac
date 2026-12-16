import Zodiac.Conjunction.Statements

namespace Zodiac.Conjunction

open Rotation Runs Counting Window Inverse Terms
open Projection (finalSign extras)
open Alternatives (partialKey visible contains records kept)

set_option maxRecDepth 8192
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char}

def hints (f : Option Char) := partialKey (Alternatives.require (begins f) (target f))
def residual := "9J|#Okf8?RTGX6FDVj%H".toList
def fee (f : Option Char) := visible (hints f) residual

theorem forced (m : form ∈ menu pad) (hw : witness k extend x)
    (h : position (z32.map k) (target form) (begins form)) : fixedLetters form k := by
  have sub : Alternatives.includes (hints form) k := contains hw (records hw h)
  have facts : ∀ t ∈ menu pad, hints t 'A' = 'O' ∧
      hints t 'M' = (if t.isSome then 'R' else 'N') ∧
      (t.isSome = true → hints t '[' = 'W') := by cases pad <;> decide +kernel
  obtain ⟨one,two,three⟩ := facts _ m
  have a := sub 'A'
  have b := sub 'M'
  have c := sub '['
  rw [one] at a
  rw [two] at b
  cases form with
  | none =>
    exact ⟨(a.resolve_left (by decide +kernel)).symm,(b.resolve_left (by decide +kernel)).symm⟩
  | some g =>
    change 'R' = ' ' ∨ 'R' = k 'M' at b
    rw [three rfl] at c
    exact ⟨(a.resolve_left (by decide +kernel)).symm,(b.resolve_left (by decide +kernel)).symm,
      (c.resolve_left (by decide +kernel)).symm⟩

theorem charged (t : holdsStart extend k) :
    Projection.order.map k =
    signs.map k ++ (signs.map k).take (leadingCount extend) ++ extras extend (k 'W') ++ residual.map k := by
  obtain ⟨u,v,w,m⟩ := t
  cases extend
  · change signs.map k ++ [k 'C',k 'L',k 'P'] ++ [k 'W'] ++ residual.map k = _
    rw [u,v,w]
    rfl
  change signs.map k ++ [k 'C',k 'L',k 'P',k 'W'] ++ [] ++ residual.map k = _
  rw [u,v,w,m rfl]
  rfl

theorem price (hw : witness k extend x)
    (h : position (z32.map k) (target form) (begins form))
    (one : fits k (small pad)) (two : fits k (large pad)) (a : Char) :
    (signs.map k).count a + ((signs.map k).take (leadingCount extend)).count a +
    (fee form).count a ≤ sharedSize pad a := by
  have n := ((fitsBoth hw.2.1 pad).mp ⟨one,two⟩).2.2 a
  have sub : Alternatives.includes (hints form) k := contains hw (records hw h)
  have p : (fee form).count a ≤ (residual.map k).count a := (kept sub residual).count_le a
  rw [(Projection.arranged.map k).count_eq a,charged (Inverse.starts hw)] at n
  simp only [List.count_append] at n
  omega

end Zodiac.Conjunction
