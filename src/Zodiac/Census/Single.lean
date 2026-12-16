import Zodiac.Census.Cases

namespace Zodiac.Census

open Rotation Runs Counting Window Inverse Terms Projection Amend Omission
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

def none (pad extend : Bool) : Sheet :=
  ⟨[],avoid (false,'H') (avoid (false,'C') (permit pad extend false))⟩

def left (pad extend : Bool) : Sheet :=
  ⟨[(false,'C')],emptyH pad extend⟩

def right (pad extend : Bool) : Sheet :=
  ⟨[(false,'H')],avoid (false,'C') (permit pad extend true)⟩

theorem countPlain : Measured plain ⟨113218560,49533120,527446080,175815360⟩ := by
  apply measure none (by decide +kernel)
  intro p e k
  simp only [none,unmarked,absentAll,permitted,plain,changedD]
  grind

theorem countOnlyH : Measured onlyH ⟨36691200,11007360,120657600,27578880⟩ := by
  apply measure right (by decide +kernel)
  intro p e k
  simp only [right,requireAll,unmarked,absentAll,permitted,onlyH,core]
  grind

theorem countOnlyC : Measured onlyC ⟨36691200,11007360,120657600,27578880⟩ := by
  apply measure left (by decide +kernel)
  intro p e k
  simp only [left,emptyH,requireAll,unmarked,absentAll,permitted,onlyC,core]
  grind

end Zodiac.Census
