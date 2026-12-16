import Zodiac.Panel.Local
import Zodiac.Covering.Transfer

namespace Zodiac.Panel

open Rotation Covering Catalog Clues Partial Multiplicity

def allowed (p : Spot) (s a : Char) : Bool :=
  if p = (0,0) then !(("AN0M".toList.contains s) && units.contains a)
  else (pins p).all (fun t => (t.1 != s || t.2 == a)) &&
    (!units.contains a || accepts (bits (s :: fiber (pins p) a)))

def signsOf (b : Menu) (a : Char) :=
  inner.filter fun s => (b.get s).contains a

def accurate (r : Rule) :=
  inner.all fun s => (r.2.get s).all alphabet.contains &&
    alphabet.all fun a => (r.2.get s).contains a == allowed r.1 s a

def simultaneous (r : Rule) :=
  units.all fun a =>
    let fixed := bits (fiber (privatePins (pins r.1)) a)
    let free := bits (signsOf r.2 a)
    routes.all fun c => accepts ((free &&& c) ||| fixed)

def conflicting (b c : Menu) :=
  inner.any fun s => (b.get s).all fun a => !(c.get s).contains a

set_option maxRecDepth 8192
set_option maxHeartbeats 60000000

theorem exactRows : table.all accurate = true := by decide +kernel

theorem sufficientRows : (table.filter fun r => r.1 != (0,0)).all simultaneous = true :=
  by decide +kernel

theorem coverage :
    (∀ p ∈ basis, p ∈ core ∨ ∃ r ∈ table, r.1 = p) ∧
    (∀ r ∈ table, r.1 = (0,0) ∨ r.1 ∈ basis) ∧
    (∃ r ∈ table, r.1 = (0,0)) := by decide +kernel

theorem clashes : ∀ rs ∈ [centers,arms], ∀ p ∈ rs, ∀ q ∈ rs,
    p ≠ q → conflicting p.2 q.2 = true := by decide +kernel

theorem separated : Separated := by
  intro rs hr k p hp q hq a b
  apply Classical.byContradiction
  intro neq
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp (clashes rs hr p hp q hq neq)
  have bad := List.all_eq_true.mp h (k s) (a _ hs)
  simp [b _ hs] at bad

theorem inside {k : Key Char} {r : Rule} (member : r ∈ table) (h : Fits k r.2) :
    Upper k inner ∧ ∀ s ∈ inner, allowed r.1 s (k s) := by
  have rules := List.all_eq_true.mp exactRows r member
  simp only [accurate,List.all_eq_true,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at rules
  have valid (s : Char) (hs : s ∈ inner) := (rules s hs).1 (k s) (h s hs)
  refine ⟨valid,fun s hs => ?_⟩
  rw [← (rules s hs).2 _ (valid _ hs),List.contains_iff_mem]
  exact h s hs

theorem fits {k : Key Char} {r : Rule} (member : r ∈ table) (upper : Upper k inner)
    (ok : ∀ s ∈ inner, allowed r.1 s (k s)) : Fits k r.2 := by
  have rules := List.all_eq_true.mp exactRows r member
  simp only [accurate,List.all_eq_true,Bool.and_eq_true,beq_iff_eq] at rules
  intro s hs
  rw [← List.contains_iff_mem,(rules s hs).2 _ (upper _ hs)]
  exact ok s hs

end Zodiac.Panel
