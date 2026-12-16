import Zodiac.Attestation.Band

namespace Zodiac.Attestation

open Rotation Runs Window Inverse
open Conjunction (short matchesKey)
open Forward (Near edits clean)

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend two : Bool} {p q u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char} {ws : List Word}

theorem wordBudget (m : ws ⊆ lexicon) :
    3 * ws.length ≤ ws.flatten.length + 2 * (ws.filter little).length := by
  induction ws with
  | nil => decide +kernel
  | cons w ws ih =>
    obtain ⟨a,s⟩ := List.cons_subset.mp m
    have h := ih s
    have pos := nonemptyWords w a
    simp only [List.length_cons,List.flatten_cons,List.length_append,List.filter_cons]
    by_cases l : w.length ≤ 2
    · rw [ite_eq_left (show little w = true from decide_eq_true l),List.length_cons]
      omega
    rw [ite_eq_right (show ¬little w = true by simpa only [little,decide_eq_true_eq] using l)]
    omega

def words (two : Bool) (p : Word) := lexicon.filter (accepts two p)
def quota (w : Word) := if little w then 1 else 0

theorem bound (h : present pad extend form ws x) (m : form ∈ Conjunction.menu pad) :
    ws.length ≤ 5 := by
  obtain ⟨short,⟨sup,num⟩,near⟩ := h
  obtain ⟨k,_,rfl⟩ := (Conjunction.criterion _ _ _ m _).mp short
  have enough := wordBudget sup
  have len := (Forward.lengths near).2
  have l : (z13.map k).length = 13 := by rw [List.length_map]; rfl
  omega

end Zodiac.Attestation
