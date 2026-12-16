import Zodiac.Floating.Six

namespace Zodiac.Floating

open Rotation Runs Window Inverse

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {joint : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}

def boundary (ext : Bool) : Key Char
  | 'A' | 'C' => 'A'
  | 'E' => 'E'
  | 'N' | 'L' | 'O' => 'N'
  | 'z' => 'Z'
  | '0' | 'P' | '9' => 'B'
  | 'K' => 'K'
  | 'W' => if ext then 'K' else 'A'
  | 'M' => 'M'
  | '[' => 'U'
  | _ => 'T'

theorem optimal : Optimal := by
  intro ext
  have s : simple (boundary ext) := by unfold simple; cases ext <;> decide +kernel
  have t : alphabetic (boundary ext) := by unfold alphabetic; cases ext <;> decide +kernel
  have r : holdsStart ext (boundary ext) := by
    unfold holdsStart
    cases ext <;> decide +kernel
  refine ⟨boundary ext,t,s,makesRun r,?_⟩
  intro e h
  let u : Word := if ext then ['B','N'] else ['A','B','N']
  have n : u.Nodup := by unfold u; cases ext <;> decide +kernel
  have f : ∀ a ∈ u, conflict true (boundary ext) a := by
    unfold conflict u
    cases ext <;> decide +kernel
  have v : u ⊆ e := by
    intro c w
    apply Classical.byContradiction
    intro absent
    exact (criterion _ _ (fun _ => s) _).mp (h _ absent) (f c w)
  have q := n.length_le_of_subset v
  unfold u at q
  cases ext <;> exact q

end Zodiac.Floating
