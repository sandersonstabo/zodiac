import Zodiac.Census.Cases

namespace Zodiac.Census

open Rotation Runs Counting Window Inverse Terms Projection Amend Omission
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

def demandBoth : List Goal := [(false,'C'),(false,'H')]

theorem dualNeeded {g : Deck} :
    marks demandBoth g k ↔ both k ∧ chosen g k := by
  simp only [demandBoth,both,requireAll,unmarked,and_assoc]

def during (pad extend : Bool) : Sheet :=
  ⟨demandBoth,restrict (restrict (permit pad extend true) 'M' 'H') '[' 'N'⟩

def before (pad extend : Bool) : Sheet :=
  ⟨demandBoth,restrict (restrict (restrict (permit pad extend true) 'E' 'H') 'N' 'E') 'z' 'S'⟩

theorem countDuring : Measured nearM ⟨79380,17640,143640,23940⟩ := by
  apply measure during (by decide +kernel)
  intro p e k
  simp only [during,dualNeeded,nearM,dual,core,permitted,true_implies,
    restricted (s := 'M') (by decide +kernel),
    restricted (s := '[') (by decide +kernel)]
  grind

theorem countBefore : Measured nearE ⟨7560,1680,13680,2280⟩ := by
  apply measure before (by decide +kernel)
  intro p e k
  simp only [before,dualNeeded,nearE,dual,core,permitted,true_implies,
    restricted (s := 'E') (by decide +kernel),
    restricted (s := 'N') (by decide +kernel),
    restricted (s := 'z') (by decide +kernel)]
  grind

def stamped (pad extend : Bool) (c : Char) :=
  restrict (restrict (restrict (permit pad extend true) 'E' 'I') 'N' 'N') 'z' c

def startAs (g : Deck) (startsS : Bool) :=
  if startsS then restrict g 'A' 'S' else forbid g 'A' 'S'

def setSix (g : Deck) (extend : Bool) (c : Char) :=
  if extend then restrict g 'K' c else g

theorem stamp {c : Char} : chosen (stamped pad extend c) k ↔
    core pad extend k ∧ k 'E' = 'I' ∧ k 'N' = 'N' ∧ k 'z' = c := by
  simp only [stamped,core,permitted,true_implies,restricted (s := 'E') (by decide +kernel),
    restricted (s := 'N') (by decide +kernel),
    restricted (s := 'z') (by decide +kernel)]
  grind

theorem sixth {g : Deck} {c : Char} : chosen (setSix g extend c) k ↔
    chosen g k ∧ (extend = true → k 'K' = c) := by
  cases extend <;> simp [setSix,restricted (s := 'K') (by decide +kernel)]

def closing (startsS pad extend : Bool) : Sheet :=
  let fixed := startAs (stamped pad extend 'C') startsS
  ⟨demandBoth,setSix (forbid (forbid fixed '0' 'S') 'K' 'S') extend 'E'⟩

theorem closingSpec (startsS p e : Bool) (k : Key Char) :
    marks (closing startsS p e).needs (closing startsS p e).supply k ↔
    nearEnd p e k ∧ (if startsS then k 'A' = 'S' else k 'A' ≠ 'S') := by
  cases startsS <;> simp only [closing,dualNeeded,nearEnd,dual,startAs,sixth,stamp,Bool.false_eq_true,
    ite_false,ite_true,restricted (s := 'A') (by decide +kernel),
    forbidden (s := 'A') (by decide +kernel),
    forbidden (s := '0') (by decide +kernel),
    forbidden (s := 'K') (by decide +kernel)] <;> grind

theorem countClosingS : Measured (fun p e k => nearEnd p e k ∧ k 'A' = 'S') ⟨3780,140,6840,190⟩ :=
  measure (closing true) (by decide +kernel) (closingSpec true)

theorem countClosingOther : Measured (fun p e k => nearEnd p e k ∧ k 'A' ≠ 'S') ⟨6020,224,11020,304⟩ :=
  measure (closing false) (by decide +kernel) (closingSpec false)

theorem countEnd : Measured nearEnd ⟨9800,364,17860,494⟩ := by
  apply (countClosingS.add countClosingOther (fun _ _ _ x y => y.2 x.2)).cast
  intros
  grind

end Zodiac.Census
