import Zodiac.Transfer.Geometry

namespace Zodiac.Transfer

open Rotation Overlap
open Inverse (atPos)
open Forward (Near fill change clean edits)
open Local (menu joins text headText)
open Grammar (Expr)

set_option maxRecDepth 32768
set_option maxHeartbeats 120000000
set_option synthInstance.maxSize 4096

variable {w u v t x y z : Word} {a b c : Char} {k : Key Char} {i j n : Nat} {d : Bool}
variable {q r : Expr} {s : String} {p : Slot} {g : Record}

def forbidden (x y : Word) (c d : Char) :=
  c ∈ y ∧ d ∈ y ∧ c ≠ d ∧
  (List.IsInfix [c,c] (retain [c,d] x) ∨ List.IsInfix [c,c] (retain [c,d] y))

instance (x y : Word) (c d : Char) : Decidable (forbidden x y c d) := by unfold forbidden; infer_instance

theorem checked : ∀ g ∈ catalogue, ∀ x ∈ Survivor.readings, ∀ p ∈ g.2, forbidden x g.1 p.1 p.2 := by
  decide +kernel

theorem impossible (h : joint x y k) (e : forbidden x y a b) : k a ≠ k b := by
  intro t
  have u := Survivor.restrict h (show ∀ c ∈ [a,b], k c = k b from by simp [t])
  exact e.2.2.1 (doubled (b:=b) u e.2.2.2 (.inr (by simp [retain,e.2.1]))).symm

def fork := "k[z".toList
def endPair := "z[".toList

theorem direction (m : x ∈ Survivor.readings) (h : joint x y k)
    (u : retain fork y = fork) (e : k 'k' = k '[') (v : k 'z' = k '[') : False := by
  have same : ∀ c ∈ fork, k c = k '[' := by
    change ∀ c ∈ ['k','[','z'], k c = k '['
    simp [e,v]
  have s : retain fork x = endPair :=
    (by decide +kernel : ∀ w ∈ Survivor.readings, retain fork w = endPair) x m
  obtain ⟨f,l,r⟩ := common_walk (Interior.reverseCommon (Survivor.restrict h same))
  rw [s] at l
  rw [u] at r
  change Walk f ['[','z'] at l
  change Walk f ['z','[','k'] at r
  exact (by decide : 'z' ≠ 'k') (l.1.symm.trans r.2.1)

def value (u v : Word) (a : Char) := atPos v (u.idxOf a)

def conflict (g : Record) (v : Word) :=
  g.2.any fun t => value g.1 v t.1 == value g.1 v t.2

def reversed (g : Record) (v : Word) :=
  value g.1 v 'k' == value g.1 v '[' && value g.1 v 'z' == value g.1 v '[' &&
  retain fork g.1 == fork

theorem read (m : a ∈ u) (k : Key Char) : value u (u.map k) a = k a := by
  have n := List.idxOf_lt_length_iff.mpr m
  rw [value,Flips.atMap n]
  simp [atPos,List.getD_eq_getElem?_getD,n,List.getElem_idxOf]

theorem lift (m : a ∈ u) (l : u.map k = fill v b) : k a = change b (value u v a) := by
  have h := List.idxOf_lt_length_iff.mpr m
  have e := congrArg List.length l
  simp [fill] at e
  rw [← read m k,l,value,Whole.letter _ (by omega)]
  rfl

theorem avoid (m : x ∈ Survivor.readings) (n : g ∈ catalogue) (h : joint x g.1 k)
    (l : g.1.map k = fill v b) (r : conflict g v = true) : False := by
  obtain ⟨p,c,t⟩ := List.any_eq_true.mp r
  have i := checked _ n _ m _ c
  apply impossible h i
  rw [lift i.1 l,lift i.2.1 l,eq_of_beq t]

theorem avoidFork (m : x ∈ Survivor.readings) (n : g ∈ catalogue) (h : joint x g.1 k)
    (l : g.1.map k = fill v b) (r : reversed g v = true) : False := by
  have seen : 'k' ∈ g.1 ∧ '[' ∈ g.1 ∧ 'z' ∈ g.1 :=
    (by decide +kernel : ∀ t ∈ catalogue, 'k' ∈ t.1 ∧ '[' ∈ t.1 ∧ 'z' ∈ t.1) g n
  simp only [reversed,Bool.and_eq_true,beq_iff_eq] at r
  apply direction m h r.2
  · rw [lift seen.1 l,lift seen.2.1 l,r.1.1]
  rw [lift seen.2.2 l,lift seen.2.1 l,r.1.2]

end Zodiac.Transfer
