import Zodiac.Edges.Statements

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

def previous (i : Nat) :=
  if i < 4 then 0 else if i < 8 then 4 else if i < 10 then 8 else if i < 12 then 10
  else if i < 16 then 12 else if i < 19 then 16 else if i < 21 then 19
  else if i < 29 then 21 else 29

def reduce (i j : Nat) : Cuts :=
  (previous i,previous j + if previous i = previous j then 1 else 0)

def begins := [0,4,8,10,12,16,19,21,29]

def gaps : List Cuts :=
  begins.flatMap fun i => ((begins.filter (i ≤ ·)).map (reduce i))

def choices : List Reading := [.plus,.four,.reduced,.ninety,.spelling]

def support (g : Cuts) := parts g.1 g.2

def layout (e : Outer) (f : Inner) (g : Cuts) := assemble e f (support g)

def goal (e : Outer) (f : Inner) (g : Cuts) (m : Reading) (jointly : Bool) :=
  expected e f m jointly g.1 g.2

def bits := [false,true]

def outers : List Outer :=
  bits.flatMap fun a => bits.flatMap fun b => bits.flatMap fun c =>
    bits.flatMap fun d => bits.map fun z => ⟨a,b,c,d,z⟩

def inners : List Inner :=
  bits.flatMap fun a => bits.flatMap fun b =>
    bits.flatMap fun c => bits.map fun d => ⟨a,b,c,d⟩

def plain : Inner := ⟨false,false,false,false⟩

def historic : Outer := ⟨true,false,false,true,false⟩

def borrowed : Inner := ⟨true,true,true,true⟩

theorem everyOuter (e : Outer) : e ∈ outers := by
  obtain ⟨a,b,c,d,r⟩ := e
  exact (by decide +kernel : ∀ a b c d r, Outer.mk a b c d r ∈ outers) a b c d r

theorem everyInner (f : Inner) : f ∈ inners := by
  obtain ⟨a,b,c,d⟩ := f
  exact (by decide +kernel : ∀ a b c d, Inner.mk a b c d ∈ inners) a b c d

theorem everyReading (m : Reading) : m ∈ choices := by cases m <;> decide

def sameBoundary (i j : Nat) :=
  ∀ b ∈ 34::begins, adjusted i j b = adjusted (reduce i j).1 (reduce i j).2 b

instance (i j : Nat) : Decidable (sameBoundary i j) := by unfold sameBoundary;infer_instance

theorem equalParts (t : sameBoundary i j) : parts i j = support (reduce i j) := by
  have bands (s n : Nat) (h : s ∈ 34::begins) (u : s+n ∈ 34::begins) :
      band i j s n = band (reduce i j).1 (reduce i j).2 s n := by
    simp only [band,t s h,t (s+n) u]
  dsimp only [support,parts]
  congr 1 <;> apply bands <;> decide

def equivalent (i j : Nat) :=
  let p := reduce i j
  p ∈ gaps ∧ sameBoundary i j ∧ (j < 4 ↔ p.2 < 4) ∧
  ∀ a ∈ [4,8,10,12], ∀ b ∈ [16,21],
    (a ≤ i ∧ i < b ∧ 21 ≤ j ∧ j < 29 ↔ a ≤ p.1 ∧ p.1 < b ∧ 21 ≤ p.2 ∧ p.2 < 29)

instance (i j : Nat) : Decidable (equivalent i j) := by
  unfold equivalent;dsimp only;infer_instance

theorem compressed : ∀ i ∈ List.range 34, ∀ j ∈ List.range 34, i < j → equivalent i j := by
  decide +kernel

theorem properties (l : i < j) (h : j < 34) : equivalent i j :=
  compressed i (List.mem_range.mpr (by omega)) j (List.mem_range.mpr h) l

theorem predicted (l : i < j) (h : j < 34) (d : Bool) :
    expected e f m d i j = goal e f (reduce i j) m d := by
  obtain ⟨_,_,q,r⟩ := properties l h
  have a : start e f d ∈ [4,8,10,12] := by unfold start;repeat' first | split | decide
  have b : (if e.easy then 16 else 21) ∈ [16,21] := by split <;> decide
  have s := r _ a _ b
  have t : regionFits e f d i j = regionFits e f d (reduce i j).1 (reduce i j).2 := by
    apply Bool.eq_iff_iff.mpr
    simp only [regionFits,Bool.and_eq_true,decide_eq_true_eq,and_assoc,s]
  simp only [goal,expected,t,q]

theorem projected (l : i < j) (h : j < 34) :
    tape e f i j = layout e f (reduce i j) := by
  unfold tape layout
  rw [equalParts (properties l h).2.1]

end Zodiac.Edges
