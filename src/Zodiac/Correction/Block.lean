import Zodiac.Correction.Alignment

namespace Zodiac.Correction

open Rotation Overlap Transfer
open Inverse (atPos)
open Forward (Near fill change clean edits)
open Local (menu joins text headText)
open Grammar (Expr)

set_option maxRecDepth 32768
set_option maxHeartbeats 120000000
set_option synthInstance.maxSize 4096

variable {w u v t x y z : Word} {a b c : Char} {k : Key Char} {i j n : Nat} {d : Bool}
variable {q r : Expr} {s : String} {p : Slot} {g : Record}
variable {act : Action} {b₀ : Char}

def forbiddenBoth (v : Word) (a b : Char) := ∀ x ∈ Survivor.readings, forbidden x v a b

instance (v : Word) (a b : Char) : Decidable (forbiddenBoth v a b) := by
  unfold forbiddenBoth; infer_instance

def distinct (v w : Word) (a : Char) :=
  !(v.contains ' ') || value v w ' ' != value v w a

def clashes (v w : Word) (q : Char × Char) : Bool :=
  value v w q.1 == value v w q.2 && q.1 != ' ' && q.2 != ' ' &&
    distinct v w q.1 && decide (forbiddenBoth v q.1 q.2)

def points (v w : Word) : Bool :=
  value v w 'k' == value v w '[' && value v w 'z' == value v w '[' &&
    distinct v w '[' && retain fork v == fork

theorem keep (h : a ∈ v) (s : a ≠ ' ') : a ∈ fill v b := by
  apply List.mem_map.mpr
  exact ⟨a,h,by simp [change,s]⟩

theorem retainKept (r : ' ' ∉ t) (s : ' ' ∉ v ∨ b ∉ t) :
    retain t (fill v b) = retain t v := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    have z := ih (s.imp_left fun h k => h (List.mem_cons_of_mem _ k))
    by_cases e : a = ' '
    · subst a
      have q := s.resolve_left (by simp)
      simpa [retain,fill,change,q,r] using z
    simp only [fill,List.map_cons,change,ite_eq_right e,retain,List.filter_cons]
    simpa [retain,fill,change] using congrArg (fun w => if t.contains a then a::w else w) z

def altered (k : Key Char) (b : Char) : Key Char := fun c => k (change b c)

theorem applied (h : (fill v b).map k = w) (m : a ∈ v) :
    value v w a = altered k b a := by
  rw [← h,fill,List.map_map]
  exact read m _

theorem identifier (h : (fill v b).map k = w) (m : a ∈ v) (s : a ≠ ' ') :
    value v w a = k a := by
  rw [applied h m]
  simp [altered,change,s]

theorem protectedValue (h : (fill v b).map k = w) (s : distinct v w a = true)
    (g : ∀ d ∈ t, k d = value v w a) : ' ' ∉ v ∨ b ∉ t := by
  by_cases q : ' ' ∈ v
  · refine .inr fun m => ?_
    have z : value v w ' ' = value v w a := by
      rw [applied h q]
      simpa [altered,change] using g b m
    simp [distinct,q,z] at s
  exact .inl q

theorem denyPair (m : x ∈ Survivor.readings) (a0 : (fill v b₀).map k = w)
    (h : joint x (fill v b₀) k) (r : clashes v w (a,b) = true) : False := by
  simp only [clashes,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq] at r
  obtain ⟨⟨⟨⟨e,p⟩,q⟩,s⟩,g⟩ := r
  obtain ⟨a1,b1,n,t⟩ := g _ m
  have i := identifier a0 a1 p
  have j := identifier a0 b1 q
  have d : k a = k b := i.symm.trans (e.trans j)
  have l : ' ' ∉ v ∨ b₀ ∉ [a,b] := protectedValue a0 s (by simp [i,d])
  have changeTape := retainKept (by simp [Ne.symm p,Ne.symm q] : ' ' ∉ [a,b]) l
  apply impossible h _ d
  exact ⟨keep a1 p,keep b1 q,n,by rwa [changeTape]⟩

theorem denyTriple (m : x ∈ Survivor.readings) (a0 : (fill v b₀).map k = w)
    (h : joint x (fill v b₀) k) (r : points v w = true) : False := by
  simp only [points,Bool.and_eq_true,beq_iff_eq] at r
  obtain ⟨⟨⟨e,p⟩,s⟩,g⟩ := r
  have inside : fork ⊆ v := by rw [← g];exact fun _ n => (List.mem_filter.mp n).1
  have i := identifier a0 (inside (by decide +kernel : 'k' ∈ fork)) (by decide)
  have j := identifier a0 (inside (by decide +kernel : '[' ∈ fork)) (by decide)
  have f := identifier a0 (inside (by decide +kernel : 'z' ∈ fork)) (by decide)
  rw [i,j] at e
  rw [f,j] at p
  have l : ' ' ∉ v ∨ b₀ ∉ fork := by
    apply protectedValue a0 s
    change ∀ d ∈ ['k','[','z'], k d = value v w '['
    simp [j,e,p]
  exact direction m h ((retainKept (by decide +kernel : ' ' ∉ fork) l).trans g) e p

end Zodiac.Correction
