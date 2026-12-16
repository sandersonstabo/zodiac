import Zodiac.Census.Sheets

namespace Zodiac.Census

open Rotation Runs Counting Window Inverse Terms Projection Amend Omission
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

def plain (pad extend : Bool) (k : Key Char) := base pad extend k ∧ changedD k

def core (pad extend : Bool) (k : Key Char) := base pad extend k ∧ openD extend k

def onlyH (pad extend : Bool) (k : Key Char) :=
  core pad extend k ∧ 'H' ∈ signs.map k ∧ 'C' ∉ signs.map k

def onlyC (pad extend : Bool) (k : Key Char) :=
  core pad extend k ∧ 'C' ∈ signs.map k ∧ 'H' ∉ signs.map k

def drained (pad extend : Bool) (k : Key Char) :=
  core pad extend k ∧ 'H' ∉ signs.map k ∧ saturated pad k

def escape (pad extend : Bool) (k : Key Char) :=
  drained pad extend k ∧ 'O' ∉ root k ∧ 'O' ∈ signs.map k

def stuck (pad extend : Bool) (k : Key Char) :=
  drained pad extend k ∧ k 'M' ≠ 'O' ∧ k '[' ≠ 'O'

def narrowCut (pad extend : Bool) (k : Key Char) :=
  drained pad extend k ∧ k 'A' = 'S' ∧ 'O' ∉ signs.map k

def earlyCut (pad extend : Bool) (k : Key Char) :=
  narrowCut pad extend k ∧ k '[' = 'E'

def lateCut (pad extend : Bool) (k : Key Char) :=
  drained pad extend k ∧ k 'E' = 'I' ∧ k 'N' = 'N' ∧ k 'z' = 'C' ∧
    k '0' ≠ 'S' ∧ 'O' ∉ signs.map k

def lateNarrow (pad extend : Bool) (k : Key Char) := lateCut pad extend k ∧ k 'A' = 'S'

def dual (pad extend : Bool) (k : Key Char) := core pad extend k ∧ both k

def nearM (pad extend : Bool) (k : Key Char) :=
  dual pad extend k ∧ k 'M' = 'H' ∧ k '[' = 'N'

def nearE (pad extend : Bool) (k : Key Char) :=
  dual pad extend k ∧ k 'E' = 'H' ∧ k 'N' = 'E' ∧ k 'z' = 'S'

def nearEnd (pad extend : Bool) (k : Key Char) :=
  dual pad extend k ∧ k 'E' = 'I' ∧ k 'N' = 'N' ∧ k 'z' = 'C' ∧ k '0' ≠ 'S' ∧
    k 'K' ≠ 'S' ∧ (extend = true → k 'K' = 'E')

def followC (pad extend : Bool) (k : Key Char) :=
  dual pad extend k ∧ finalFive extend k ∧ k 'z' = 'C' ∧ k 'K' = 'S'

def followH (pad extend : Bool) (k : Key Char) :=
  dual pad extend k ∧ finalFive extend k ∧ k 'z' = 'H'

def demands : List Goal := [(false,'C'),(false,'G'),(false,'M'),(false,'V'),(true,'L')]

def emptyH (pad extend : Bool) := avoid (false,'H') (permit pad extend true)

theorem allRequired {g : Deck} :
    marks demands g k ↔ saturated false k ∧ chosen g k := by
  have one : lone false = ['C','G','M','V'] := rfl
  simp only [demands,requireAll,requireRoot,unmarked,saturated,one,List.cons_subset,List.nil_subset]
  grind

theorem rawOnly : drained pad extend k →
    pad = false := fun h => tight h.2.2

theorem restrictedToRaw : (pad = false ∧ saturated false k ∧ chosen (emptyH false extend) k) ↔
    drained pad extend k := by
  simp only [emptyH,absentAll,permitted,true_implies]
  constructor
  · rintro ⟨rfl,t,z,h⟩
    exact ⟨z,h,t⟩
  intro d
  have eq := rawOnly d
  subst pad
  exact ⟨rfl,d.2.2,d.1,d.2.1⟩

end Zodiac.Census
