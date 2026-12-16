import Zodiac.Forward.Left

namespace Zodiac.Forward

open Rotation Runs Counting Window Inverse Terms
open Grammar (Expr choices term)

set_option maxRecDepth 8192
set_option maxHeartbeats 94000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend : Bool} {u v w x y z : Word} {i j n : Nat} {a b : Char}
variable {q p : Expr} {d : String}

open Alternatives (partialKey deficit records contains covered)

def eligible (pad : Bool) (i : Nat) (w : Word) :=
  let t := Alternatives.require i w
  let l := partialKey t
  Grammar.costs pad t ∧ deficit (small pad) l (5,13) ∧ deficit (large pad) l (5,13)

instance (pad : Bool) (i : Nat) (w : Word) : Decidable (eligible pad i w) := by
  unfold eligible
  infer_instance

theorem force (s : simultaneous pad extend x y) (h : Terms.position y w i) : eligible pad i w := by
  obtain ⟨k,t,rfl,f,g⟩ := s
  have a := records t h
  have b := contains t a
  have c := (fitsBoth t.2.1 pad).mp ⟨f,g⟩
  exact ⟨Grammar.charge t f g a,covered c.1 b _ (by decide +kernel),covered c.2.1 b _ (by decide +kernel)⟩

theorem member (s : simultaneous pad extend x y) (h : Terms.position y w i) : w ⊆ Partial.alphabet := by
  obtain ⟨_,sig,_⟩ := (decode _ _ _ _).mp s
  rw [← h.2]
  exact List.Subset.trans (List.take_subset _ _) (List.Subset.trans (List.drop_subset _ _) sig.2.1)

theorem filled (s : simultaneous pad extend x y) (h : Terms.position y (u ++ fill v a) i)
    (n : ' ' ∈ v) : a ∈ Partial.alphabet := by
  exact member s (splitPos h).2 (List.mem_map.mpr ⟨_,n,rfl⟩)

def finishers (j : Nat) : List (String × Expr) :=
  if j = 14 then shortTail else [("AND","AN",false)]

theorem lookup (h : lastChoice j d p) (hc : (j,q,w) ∈ corrections) :
    (d,p) ∈ finishers j := by
  have two : ∀ t ∈ corrections, t.1 = 14 ∨ t.1 = 16 := by decide +kernel
  unfold finishers
  split
  · exact h.2.1 (by assumption)
  · have e := (two _ hc).resolve_left (by assumption)
    exact List.mem_singleton.mpr (h.2.2 e)

def testedFront (t : First) (a : Char) := t.2.1.1.toList ++ fill t.2.2 a
def beginAt (t : First) (a : Char) := t.1 - (testedFront t a).length
def narrowSet := lone true ++ long

theorem testFirst : ∀ t ∈ corrections, ' ' ∈ t.2.2 ∧
    ∀ a ∈ Partial.alphabet, tests false (testedFront t a) (beginAt t a) → a ∈ narrowSet := by
  decide +kernel

theorem identified (s : simultaneous pad extend x y)
    (h : Terms.position y (q.1.toList ++ fill w a) i)
    (hc : (i+(q.1.toList ++ fill w a).length,q,w) ∈ corrections) :
    a ∈ narrowSet := by
  have f := testFirst _ hc
  refine f.2 _ (filled s h f.1) ?_
  simpa only [testedFront,beginAt,Nat.add_sub_cancel] using Grammar.lowerBand s h

end Zodiac.Forward
