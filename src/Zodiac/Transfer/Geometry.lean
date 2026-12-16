import Zodiac.Transfer.Statements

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

def valid (i j : Nat) :=
  i < j → Flips.projected i j ∈ catalogue.map Prod.fst ∧
  (Flips.projected i j = Survivor.tape ↔ j < 4)

instance (i j : Nat) : Decidable (valid i j) := by unfold valid; infer_instance
instance (p : Slot) (u : Word) : Decidable (sites p u) := by unfold sites; infer_instance

theorem coverage : ∀ i ∈ List.range 34, ∀ j ∈ List.range 34, valid i j := by
  decide +kernel

theorem included (l : i < j) (h : j < 34) :
    Flips.projected i j ∈ catalogue.map Prod.fst ∧ (Flips.projected i j = Survivor.tape ↔ j < 4) :=
  coverage i (List.mem_range.mpr (by omega)) j (List.mem_range.mpr h) l

theorem bounded : ∀ p ∈ slots, p.1 ≤ 2 ∧ 20 ≤ p.2 ∧ p.2 ≤ 24 := by decide +kernel

theorem complete : ∀ g ∈ catalogue, slot g.1 ∈ slots ∧ sites (slot g.1) g.1 := by
  decide +kernel

theorem record (l : i < j) (h : j < 34) :
    ∃ p ∈ slots, ∃ g ∈ region p, g.1 = Flips.projected i j := by
  obtain ⟨g,m,e⟩ := List.mem_map.mp (included l h).1
  exact ⟨_,(complete _ m).1,g,List.mem_filter.mpr ⟨m,beq_self_eq_true _⟩,e⟩

theorem coordinates (m : g ∈ region p) : sites p g.1 := by
  obtain ⟨c,e⟩ := List.mem_filter.mp m
  rw [← eq_of_beq e]
  exact (complete _ c).2

theorem meet (l : p ∈ slots) (h : sites p u) (k : Key Char) : agrees p (u.map k) := by
  obtain ⟨a,_,c⟩ := bounded _ l
  obtain ⟨n,x,y,i,j,b,t⟩ := h
  unfold agrees
  rw [List.length_map,Flips.atMap (show 5 < u.length by omega),
    Flips.atMap (show 13 < u.length by omega),Flips.atMap (show p.1 < u.length by omega),
    Flips.atMap (show 31 < u.length by omega),Flips.atMap (show p.1+1 < u.length by omega),
    Flips.atMap (show p.2 < u.length by omega),x,y,i,j,b,t]
  exact ⟨n,rfl,rfl,rfl⟩

end Zodiac.Transfer
