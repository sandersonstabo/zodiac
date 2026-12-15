import Zodiac.Placement.Bounds
import Zodiac.Clues.Witness

namespace Zodiac.Placement

open Rotation Clues

structure Witness where
  code : String
  start : Nat
  gap : Nat
  cycles : List String

def Supplies (w : String) (a b : Word) (n : Nat) (d : Witness) : Prop :=
  d.start < 20 ∧ d.gap < 20-d.start ∧
  z13.map (Clues.lookup d.code) = w.toList ∧ Example (Clues.lookup d.code) d.cycles ∧
  mismatches (Clues.lookup d.code) (place a b d.start d.gap) = n

instance (w : String) (a b : Word) (n : Nat) (d : Witness) : Decidable (Supplies w a b n d) := by
  unfold Supplies
  infer_instance

def Requires (w : String) (a b : Word) (n : Nat) :=
  ∀ m ∈ placements a b, Inside m ∧ n ≤ bound w m

instance (w : String) (a b : Word) (n : Nat) : Decidable (Requires w a b n) := by
  unfold Requires
  infer_instance

theorem minimum {w : String} {a b : Word} {n : Nat} {d : Witness}
    (floor : Requires w a b n) (achieve : Supplies w a b n d) : Minimum w a b n := by
  obtain ⟨start,gap,reads,cycles,cost⟩ := achieve
  constructor
  · intro k valid text m hm
    obtain ⟨inside,low⟩ := floor _ hm
    exact Nat.le_trans low (lower valid text _ inside)
  · refine ⟨_,demonstrates cycles,reads,_,?_,cost⟩
    exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr start,
      List.mem_map_of_mem (List.mem_range.mpr gap)⟩

end Zodiac.Placement
