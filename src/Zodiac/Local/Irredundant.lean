import Zodiac.Local.Tests

namespace Zodiac.Local

open Rotation Window Inverse
open Grammar (Expr Shape choices term fitting connects present)

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad d : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {p q : Expr} {m : Shape} {s : String}

theorem complete (r : Test) : r ∈ allTests := by cases r <;> decide +kernel

theorem equivalence (y : Word) : legal y ↔ y.length = 32 ∧ (∀ r, check y r = true) := by
  have h : (∀ r, check y r = true) ↔ ∀ r ∈ allTests, check y r = true := by
    exact ⟨fun f r _ => f r,fun f r => f r (complete r)⟩
  rw [h]
  simp [legal,check,allTests]
  grind

theorem irredundant : Irredundant := by
  intro t
  refine ⟨(exampleRow t).1,(exampleRow t).2,?_,?_,?_,?_,?_,?_⟩
  · cases t <;> decide +kernel
  · cases t <;> decide +kernel
  · cases t <;> decide +kernel
  · cases t <;> decide +kernel
  · intro r
    cases t <;> cases r <;> decide +kernel
  unfold fitting present connects Terms.apart Terms.position
  cases t <;> decide +kernel

end Zodiac.Local
