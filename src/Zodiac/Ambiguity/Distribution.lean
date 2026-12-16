import Zodiac.Ambiguity.Tally

namespace Zodiac.Ambiguity

open Rotation Runs Counting Window Inverse Terms
open Projection (grows respects selections selectedLength)
open Conjunction (short readOff sequence big)

set_option maxRecDepth 8192
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {ps : List Word} {p : Word} {event : Nat → Bool}

theorem totalMatches (pad extend : Bool) : tally pad extend yes = total pad extend := by
  cases pad <;> cases extend <;> decide +kernel

theorem checked (pad extend : Bool) : ∀ n ∈ [1,2,3,4,5,6,7,8],
    tally pad extend (amount n) = (spectrum pad extend).getD (n-1) 0 := by
  cases pad <;> cases extend <;> decide +kernel

theorem allCases : All := by
  intro pad extend
  rw [← totalMatches]
  exact anyPositive pad extend

theorem distribution : Distribution := by
  intro pad extend n positive
  by_cases h : n ≤ 8
  · have m : n ∈ [1,2,3,4,5,6,7,8] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    rw [← checked pad extend _ m]
    exact exactCount pad extend n positive
  have len : (spectrum pad extend).length ≤ 8 := by cases pad <;> cases extend <;> decide +kernel
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega),Option.getD_none]
  exact Size.empty fun _ f => h (bounded f)

end Zodiac.Ambiguity
