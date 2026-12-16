import Zodiac.Alternatives.Statements

namespace Zodiac.Alternatives

open Rotation Runs Counting Window Inverse Terms
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

variable {z : Word} {q : SizeProfile}

theorem driftCount (h : change y z r) (hy : y.length = 32) (hz : z.length = 32)
    (a : Char) (n : Nat) (hn : n ≤ 32) :
    (y.take n).count a + (if r < n ∧ atPos z r = a then 1 else 0) =
    (z.take n).count a + (if r < n ∧ atPos y r = a then 1 else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (by omega)
    have ey : n < y.length := by omega
    have ez : n < z.length := by omega
    rw [List.take_succ_eq_append_getElem ey,List.take_succ_eq_append_getElem ez,
      List.count_append,List.count_append,List.count_singleton,List.count_singleton,
      ← Inverse.atIndex ey,← Inverse.atIndex ez]
    simp only [beq_iff_eq]
    by_cases same : n = r
    · subst n
      simp only [Nat.lt_irrefl,false_and,ite_false,Nat.lt_succ_self,true_and] at prev ⊢
      omega
    have hold := h.2.2 n (List.mem_range.mpr (by omega)) same
    have lt : r < n+1 ↔ r < n := by omega
    simp only [hold,lt]
    omega

theorem joined (cy : copiesAgree y) (cz : copiesAgree z) (h : change y z r)
    {d : Nat × Nat} (hd : d ∈ pairs) :
    atPos y d.1 = atPos z d.1 ∧ d.1 ≠ r ∧ d.2 ≠ r := by
  have bd : ∀ t ∈ pairs, t.1 < t.2 ∧ t.2 < 32 := by decide +kernel
  obtain ⟨lt,hi⟩ := bd _ hd
  have m := cy.2 _ hd
  have n := cz.2 _ hd
  have eq : atPos y d.1 = atPos z d.1 := by
    by_cases same : d.1 = r
    · rw [m,n]
      exact h.2.2 _ (List.mem_range.mpr hi) (by omega)
    exact h.2.2 _ (List.mem_range.mpr (by omega)) same
  refine ⟨eq,?_,?_⟩
  · rintro rfl
    exact h.2.1 eq
  · rintro rfl
    exact h.2.1 (m.symm.trans (eq.trans n))

theorem increase : Increase := by
  intro p q y z r cy cz f g h d hd
  obtain ⟨eq,neq,_⟩ := joined cy cz h hd
  have bd : ∀ t ∈ pairs, t.1 < t.2 ∧ t.2 < 32 := by decide +kernel
  obtain ⟨lt,hi⟩ := bd _ hd
  have one := f _ hd
  have two := g _ hd
  dsimp only at one two
  rw [← eq] at two
  have left := driftCount h cy.1 cz.1 (atPos y d.1) d.1 (by omega)
  have right := driftCount h cy.1 cz.1 (atPos y d.1) d.2 (by omega)
  simp only [oneMore]
  intro higher
  by_cases added : atPos z r = atPos y d.1 <;>
    by_cases removed : atPos y r = atPos y d.1 <;>
    by_cases past : r < d.1 <;> by_cases prior : r < d.2 <;>
    simp only [added,removed,prior,past,true_and,false_and,ite_true,ite_false] at left right <;>
    first | omega | exact ⟨by omega,by omega,by omega,added⟩

end Zodiac.Alternatives
