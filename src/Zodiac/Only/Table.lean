import Zodiac.Only.Closest
import Zodiac.Turns.Before

namespace Zodiac.Only

open Rotation Clues Partial Covering Turns Spelling

def allowed (p : Spot) := p.2 = 9 ∧ 15 ≤ p.1 ∧ p.1 ≤ 20

def afterS (p : Spot) := ∃ c ∈ z32.drop 14, (c,'S') ∈ pins p ∧ c ∉ (z32.drop 5).take 9

def clash (p : Spot) :=
  5 ≤ (extra p 'I').length + (extra p 'N').length + 1 ∨
  (('O','N') ∈ pins p ∧ 2 ≤ (extra p 'I').length) ∨
  (allowed p ∧ ('O','S') ∈ pins p ∧ afterS p)

instance (p : Spot) : Decidable (clash p) := by
  unfold clash afterS allowed
  infer_instance

def candidates := spots.filter fun p => decide (Coherent (form 'I' ++ pins p))

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem table : ∀ p ∈ candidates, Turns.Nonempty p 'I' ∧ Turns.Nonempty p 'N' ∧ clash p :=
  by decide +kernel

theorem check {w : Schedule} {p : Spot} (h : possible w p) (alt : Matches w.key (form 'I')) :
    Turns.Nonempty p 'I' ∧ Turns.Nonempty p 'N' ∧ clash p := by
  refine table p (List.mem_filter.mpr ⟨h.2.1,decide_eq_true (consistent (k := w.key) ?_)⟩)
  intro q mem
  exact (List.mem_append.mp mem).elim (alt q) (h.2.2.1 q)

end Zodiac.Only
