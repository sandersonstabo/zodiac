import Zodiac.Floating.Logic

namespace Zodiac.Floating

open Rotation Runs Window Inverse

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {joint : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}

def exampleKey : Key Char
  | 'C' | 'N' | 'L' => 'C'
  | '9' | '0' => 'B'
  | 'O' | 'K' | 'J' => 'F'
  | 'E' => 'E'
  | 'z' => 'D'
  | 'M' => 'M'
  | '[' => 'U'
  | _ => 'A'

def needed (b : Bool) : Word := if b then ['C','B','F'] else ['C','F']

theorem sharp : Sharp := by
  intro j
  have s : simple exampleKey := by unfold simple; decide +kernel
  have t : alphabetic exampleKey := by unfold alphabetic; decide +kernel
  refine ⟨exampleKey,t,fun _ => s,?_⟩
  intro e h
  have n : (needed j).Nodup := by cases j <;> decide +kernel
  have f : ∀ a ∈ needed j, conflict j exampleKey a := by
    unfold conflict
    cases j <;> decide +kernel
  have v : needed j ⊆ e := by
    intro c w
    apply Classical.byContradiction
    intro absent
    exact (criterion _ _ (fun _ => s) _).mp (h _ absent) (f c w)
  have q := n.length_le_of_subset v
  change (if j then 3 else 2) ≤ e.length
  cases j <;> exact q

end Zodiac.Floating
