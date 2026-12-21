import Zodiac.Edges.Witness

namespace Zodiac.Edges

open Rotation Overlap Transfer Correction
open Inverse (atPos)
open LastRow (orient)
open Forward (Near fill change clean)
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000
set_option synthInstance.maxSize 4096

variable {w u v t x y z : Word} {a b c : Char} {k : Key Char} {i j n : Nat}
variable {e : Outer} {f : Inner} {g : Cuts} {m : Reading} {r : Action} {s : Char}

set_option Elab.async false

theorem first (m : Reading) (h : m ≠ .ninety) : splitForm m (0,1) := by
  intro a b
  cases m <;> first | contradiction | (cases a <;> cases b <;> decide +kernel)

theorem ninetyForms (g : Cuts) (h : g ∈ window .ninety) : splitForm .ninety g := by
  simp only [window,List.mem_cons,List.not_mem_nil,or_false] at h
  intro a b
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> cases a <;> cases b <;> decide +kernel

theorem byWindow (h : g ∈ window m) : splitForm m g := by
  by_cases n : m = .ninety
  · subst m
    exact ninetyForms _ h
  have e : g = (0,1) := by
    cases m <;> first | contradiction | simpa [window] using h
  subst g
  exact first m n

theorem available (l : g ∈ gaps) (q : goal e f g m false = true) : enoughAt e f g m := by
  obtain ⟨s,r⟩ := compact l q
  have b : supported e g m = true := by rw [s];exact byWindow r _ _
  have h := List.all_eq_true.mp b _ (everyInner f)
  simpa only [q,Bool.not_true,Bool.false_or,decide_eq_true_eq] using h

end Zodiac.Edges
