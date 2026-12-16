import Zodiac.Local.List
import Zodiac.Local.Preservation

namespace Zodiac.Local

open Rotation Window Inverse
open Grammar (Expr Shape choices term fitting connects present)

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad d : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {p q : Expr} {m : Shape} {s : String}

theorem shortest : ∀ d, ∀ p ∈ menu d, minSize d ≤ (term d p).length := by decide +kernel

theorem included (f : legal y) (hq : q ∈ menu d) (hp : p ∈ menu (!d))
    (hs : s ∈ joins) (h : Terms.position y (text d q s p) i) :
    (i,q,s,p) ∈ rows d := by
  have k := h.1
  rw [text,List.length_append] at k
  have g := shortest _ _ hp
  have a : i ∈ starts d q s :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),pass (part h) f⟩
  refine List.mem_flatMap.mpr ⟨q,hq,List.mem_flatMap.mpr ⟨s,hs,List.mem_flatMap.mpr ⟨i,a,?_⟩⟩⟩
  refine List.mem_filterMap.mpr ⟨p,hp,?_⟩
  have u := pass h f
  unfold text at u
  simp [k,u]

theorem exactRow (f : legal y) (hq : q ∈ menu d) (hp : p ∈ menu (!d))
    (hs : s ∈ joins) (h : Terms.position y (text d q s p) i) :
    d = true ∧ (i,q,s,p) = finalRow := by
  have a := included f hq hp hs h
  cases d with
  | false => rw [forward] at a; contradiction
  | true =>
    have b : (i,q,s,p) ∈ reduced := List.mem_filter.mpr ⟨a,recurring h f⟩
    have c : (i,q,s,p) ∈ last := List.mem_filter.mpr ⟨b,decide_eq_true (cap h f)⟩
    rw [alone,List.mem_singleton] at c
    exact ⟨rfl,c⟩

theorem restriction : Restriction := by
  rintro y f ⟨i,p,j,q⟩ s ⟨hp,hq,_⟩ hs ⟨r,t⟩ ⟨_,⟨e,l⟩|⟨e,l⟩⟩
  · change i + (term false p).length + s.length = j at e
    subst j
    change Terms.position y (term false p) i at r
    change Terms.position y (term true q) (i + (term false p).length + s.length) at t
    rw [← String.length_toList,Nat.add_assoc,← List.length_append] at t
    have g := exactRow (d:=false) f (q:=p) (p:=q) hp hq hs (together (together r l) t)
    exact Bool.false_ne_true g.1 |>.elim
  · change j + (term true q).length + s.length = i at e
    subst i
    change Terms.position y (term false p) (j + (term true q).length + s.length) at r
    change Terms.position y (term true q) j at t
    rw [← String.length_toList,Nat.add_assoc,← List.length_append] at r
    have h : Terms.position y (text true q s p) j := together (together t l) r
    have g := (exactRow (d:=true) f (q:=q) (p:=p) hq hp hs h).2
    simp only [finalRow,Prod.mk.injEq] at g
    obtain ⟨rfl,rfl,rfl,rfl⟩ := g
    exact ⟨rfl,rfl,h⟩

end Zodiac.Local
