import Zodiac.Edges.Narrow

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

def conflictAt (v w : Word) (a b : Char) :=
  value v w a == value v w b && a != ' ' && b != ' ' &&
  distinct v w a && decide (forbidden [] v a b)

def internal (v w : Word) :=
  conflictAt v w 'O' 'W' || conflictAt v w 'O' 'z' ||
  conflictAt v w '9' '|' || conflictAt v w 'O' '9'

def mirror (v w : Word) (a b : Char) :=
  v.contains a && v.contains b && value v w a == value v w b

def repeated (v w : Word) := mirror v w 'M' 'C' || mirror v w 'A' '9'

def failure (e : Outer) (f : Inner) (g : Cuts) (τ : Trial) :=
  let v := applyStep (layout e f g) τ
  let m := τ.reading
  if goal e f g m false then goal e f g m true || repeated v (word m)
  else internal v (word m)

def repeatedIn (x : Word) (a b : Char) := List.IsInfix [a,a] (retain [a,b] x)

def hostile (x : Word) := repeatedIn x 'A' '9' ∧ repeatedIn x 'M' 'C'

instance (x : Word) : Decidable (hostile x) := by unfold hostile repeatedIn;infer_instance

theorem ink : hostile z13 := by decide +kernel

theorem inkAlso : hostile (short e f) := by
  have t : ∀ e ∈ outers, ∀ f ∈ inners, hostile (short e f) := by decide +kernel
  exact t _ (everyOuter _) _ (everyInner _)

theorem rejected (h : (fill v s).map k = w) (q : joint x (fill v s) k)
    (r : conflictAt v w a b = true) : False := by
  simp only [conflictAt,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq] at r
  obtain ⟨⟨⟨⟨eq,a₀⟩,b₀⟩,d⟩,a₁,b₁,n,r⟩ := r
  have i := identifier h a₁ a₀
  have l := identifier h b₁ b₀
  have pr : k a = k b := i.symm.trans (eq.trans l)
  have alive : ' ' ∉ v ∨ s ∉ [a,b] := protectedValue h d (by simp [i,pr])
  have old := retainKept (by simp [Ne.symm a₀,Ne.symm b₀] : ' ' ∉ [a,b]) alive
  apply Transfer.impossible q _ pr
  refine ⟨keep a₁ a₀,keep b₁ b₀,n,.inr ?_⟩
  rw [old]
  exact r.resolve_left (by simp [retain])

theorem noInternal (h : (fill v s).map k = w) (q : joint x (fill v s) k)
    (r : internal v w = true) : False := by
  simp only [internal,Bool.or_eq_true] at r
  rcases r with ((r|r)|r)|r <;> exact rejected h q r

theorem fromX (h : (fill v s).map k = w) (q : joint x (fill v s) k)
    (a₀ : a ≠ ' ') (b₀ : b ≠ ' ') (n : a ≠ b) (p : repeatedIn x a b)
    (c : mirror v w a b = true) : False := by
  simp only [mirror,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at c
  obtain ⟨⟨i,j⟩,r⟩ := c
  rw [identifier h i a₀,identifier h j b₀] at r
  exact Transfer.impossible q ⟨keep i a₀,keep j b₀,n,.inl p⟩ r

theorem noRepeat (h : (fill v s).map k = w) (q : joint x (fill v s) k)
    (l : hostile x) (r : repeated v w = true) : False := by
  rcases Bool.or_eq_true_iff.mp r with c|c
  · exact fromX h q (by decide) (by decide) (by decide) l.2 c
  exact fromX h q (by decide) (by decide) (by decide) l.1 c

end Zodiac.Edges
