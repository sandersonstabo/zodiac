import Zodiac.Whole.Draw

namespace Zodiac.Whole

open Rotation Window Inverse
open Forward (Near)
open Grammar (Expr)
open Local (menu joins text headText)

set_option maxRecDepth 32768
set_option maxHeartbeats 98000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {d link : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {q p : Expr} {s : String}

open Forward (edits change fill clean)

def directions := Inverse.pairs ++ Inverse.pairs.map Prod.swap

def required (w : Word) (a : Char) :=
  ∃ p ∈ directions, atPos w p.1 = ' ' ∧ atPos w p.2 ≠ ' ' ∧ atPos w p.2 = a

instance (w : Word) (a : Char) : Decidable (required w a) := by
  unfold required
  infer_instance

def guess (v : Word) : Char :=
  if atPos v 0 == ' ' then atPos v 25 else
  if atPos v 25 == ' ' then atPos v 0 else
  if atPos v 1 == ' ' then atPos v 31 else
  if atPos v 31 == ' ' then atPos v 1 else
  if atPos v 5 == ' ' then atPos v 13 else
  atPos v 5

def proper (v : Word) := decide (required v (guess v))

theorem unique (h : copiesAgree (fill v a)) (g : proper v = true) : a = guess v := by
  obtain ⟨⟨i,j⟩,d,r,s,t⟩ := of_decide_eq_true g
  have z : ∀ p ∈ directions, p.1 < 32 ∧ p.2 < 32 := by decide +kernel
  have l : v.length = 32 := by simpa [fill] using h.1
  have b := z _ d
  have e : atPos (fill v a) i = atPos (fill v a) j := by
    rcases List.mem_append.mp d with f|f
    · exact h.2 (i,j) f
    obtain ⟨⟨k,m⟩,p,r⟩ := List.mem_map.mp f
    simp only [Prod.swap,Prod.mk.injEq] at r
    obtain ⟨rfl,rfl⟩ := r
    exact (h.2 (k,m) p).symm
  change i < 32 ∧ j < 32 at b
  rw [letter _ (by omega),letter _ (by omega)] at e
  change atPos v i = ' ' at r
  change atPos v j ≠ ' ' at s
  simp only [change,r,ite_eq_right s] at e
  exact e.trans t

def masks (w : Word) := (edits w).filter feasible
def outcomes (w : Word) := (masks w).map fun v => fill v (guess v)

def checked (w : Word) :=
  !(w.contains ' ') && (w.length == 31 || w.length == 32) &&
  !(w.length == 32 && pair w 0 25 && pair w 1 31 && pair w 5 13) &&
  (masks w).all proper

theorem represented (c : checked w = true) (h : Near w y) (g : copiesAgree y) :
    y ∈ outcomes w := by
  simp only [checked,Bool.and_eq_true] at c
  obtain ⟨v,m,b,rfl⟩ := Forward.encode h (by simpa [clean] using c.1.1.1)
  have s : v ∈ masks w := List.mem_filter.mpr ⟨m,good g⟩
  have eq := unique g (List.all_eq_true.mp c.2 v s)
  exact List.mem_map.mpr ⟨v,s,by rw [eq]⟩

theorem admitted (c : checked w = true) (h : y ∈ outcomes w) : Near w y := by
  simp only [checked,Bool.and_eq_true] at c
  obtain ⟨v,m,rfl⟩ := List.mem_map.mp h
  exact decode (List.mem_filter.mp m).1 (by simpa [clean] using c.1.1.1) _

end Zodiac.Whole
