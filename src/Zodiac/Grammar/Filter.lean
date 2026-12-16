import Zodiac.Grammar.Front

namespace Zodiac.Grammar

open Rotation Runs Counting Window Inverse Terms

set_option maxRecDepth 8192
set_option maxHeartbeats 44000000
set_option synthInstance.maxSize 2048

variable {k l : Key Char} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {m : Shape} {q : Expr} {o : Option String} {s : String} {d : Bool}

open Alternatives (Pins consistent consult partialKey individual contains agrees budget kept records)
variable {p q' : Pins}

def marks (m : Shape) :=
  Alternatives.require m.1 (first m) ++ Alternatives.require m.2.2.1 (second m)

def costs (pad : Bool) (p : Pins) :=
  let k := partialKey p
  consistent (consult p) p ∧ (Alternatives.visible k signs).Nodup ∧ budget (sharedSize pad) k

instance (pad : Bool) (p : Pins) : Decidable (costs pad p) := by
  unfold costs consistent
  infer_instance

theorem charge (s : witness k extend x) (f : fits k (small pad)) (g : fits k (large pad))
    (h : consistent k p) : costs pad p := by
  have sub := contains s h
  have cap := ((fitsBoth s.2.1 pad).mp ⟨f,g⟩).2.2
  exact ⟨agrees h,individual sub s,fun c _ => Nat.le_trans ((kept sub distinctSigns).count_le c) (cap c)⟩

theorem cat (h : consistent k p) (g : consistent k q') : consistent k (p ++ q') := by
  intro c hc
  exact (List.mem_append.mp hc).elim (h c) (g c)

theorem pinned (s : witness k extend x) (h : present m (z32.map k)) : consistent k (marks m) :=
  cat (records s h.1) (records s h.2)

theorem affordable (h : fitsWords pad extend m x y) : costs pad (marks m) := by
  obtain ⟨⟨_,s,rfl,f,g⟩,_,a⟩ := h
  exact charge s f g (pinned s a)

def choice (pad : Bool) (m : Shape) :=
  if endB m = m.1 then (m,some "") ∈ results pad else (m,none) ∈ results pad

instance (pad : Bool) (m : Shape) : Decidable (choice pad m) := by
  unfold choice
  split <;> infer_instance

theorem trim (pad : Bool) : ∀ m ∈ candidates, costs pad (marks m) → choice pad m := by
  cases pad <;> decide +kernel

theorem listed (h : fitsWords pad extend m x y) : choice pad m :=
  trim pad _ (narrowed h) (affordable h)

end Zodiac.Grammar
