import Zodiac.Grammar.Filter

namespace Zodiac.Grammar

open Rotation Runs Counting Window Inverse Terms

set_option maxRecDepth 8192
set_option maxHeartbeats 44000000
set_option synthInstance.maxSize 2048

variable {k l : Key Char} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {m : Shape} {q : Expr} {o : Option String} {s : String} {d : Bool}

def more (m : Shape) (s : String) := marks m ++ Alternatives.require (endB m) s.toList

def permit (pad : Bool) (m : Shape) :=
  ∀ s ∈ links, endB m + s.length = m.1 →
    costs pad (more m s) → (m,some s) ∈ results pad

instance (pad : Bool) (m : Shape) : Decidable (permit pad m) := by
  unfold permit
  infer_instance

theorem onlyLinked (pad : Bool) :
    ∀ m ∈ ((results pad).map Prod.fst).eraseDups, permit pad m := by
  cases pad <;> decide +kernel

theorem determined (h : fitsWords pad extend m x y) : m ∈ ((results pad).map Prod.fst).eraseDups := by
  apply List.mem_eraseDups.mpr
  have l := listed h
  unfold choice at l
  split at l <;> exact List.mem_map.mpr ⟨_,l,rfl⟩

theorem forward (h : fitsWords pad extend m x y) : m.2.2.1 < endA m := by
  have bound := (order h).2.2.1
  simp only [endB,second,measure,ite_true] at bound
  unfold endA
  omega

theorem joins (h : fitsWords pad extend m x y) (l : connects m y s) :
    (m,some s) ∈ results pad := by
  obtain ⟨link,side⟩ := l
  rcases side with ⟨e,_⟩|⟨e,part⟩
  · have bad := forward h
    omega
  apply onlyLinked pad m (determined h) s link e
  obtain ⟨⟨_,w,rfl,p,q⟩,_,a⟩ := h
  exact charge w p q (cat (pinned w a) (Alternatives.records w part))

theorem necessary {c : Case} (h : found pad extend c) : c ∈ results pad := by
  obtain ⟨m,_|s⟩ := c
  · obtain ⟨_,_,w,l⟩ := h
    have e : endB m ≠ m.1 := l.2
    simpa only [choice,e,ite_false] using listed w
  obtain ⟨_,_,w,l⟩ := h
  exact joins w l

end Zodiac.Grammar
