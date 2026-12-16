import Zodiac.Grammar.Connect
import Zodiac.Grammar.Examples

namespace Zodiac.Grammar

open Rotation Runs Counting Window Inverse Terms

set_option maxRecDepth 8192
set_option maxHeartbeats 44000000
set_option synthInstance.maxSize 2048

variable {k l : Key Char} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {m : Shape} {q : Expr} {o : Option String} {s : String} {d : Bool}

theorem classification : Classification := by
  intro pad extend c
  exact ⟨necessary,sufficient⟩

theorem sizes : Sizes := by
  intro pad
  cases pad <;> decide +kernel

def joined (c : Case) := c.2 == some "AND" || c.2 == some "PLUS"

theorem conjunction : Conjunction := by
  intro pad ext m s word
  have selecting : joined (m,some s) = true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at word
    rcases word with rfl|rfl <;> rfl
  have slice : (results pad).filter joined = [(singled,some "AND")] := by
    cases pad <;> decide +kernel
  rw [classification]
  constructor
  · intro h
    have mem := List.mem_filter.mpr ⟨h,selecting⟩
    simpa only [slice,List.mem_singleton,Prod.mk.injEq,Option.some.injEq] using mem
  rintro ⟨rfl,rfl⟩
  exact (List.mem_filter.mp (show (singled,some "AND") ∈ (results pad).filter joined by rw [slice]; simp)).1

end Zodiac.Grammar
