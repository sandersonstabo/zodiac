import Zodiac.Census.Cases

namespace Zodiac.Census

open Rotation Runs Counting Window Inverse Terms Projection Amend Omission
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

def noO (extend : Bool) := avoid (false,'O') (emptyH false extend)

def middle (extend : Bool) : Sheet :=
  ⟨demands,restrict (noO extend) 'A' 'S'⟩

def beginning (extend : Bool) : Sheet :=
  ⟨demands,restrict (middle extend).supply '[' 'E'⟩

def endingAt (extend startsS : Bool) : Sheet :=
  let starting := restrict (noO extend) 'A' (if startsS then 'S' else 'L')
  let fixed := restrict (restrict (restrict starting 'E' 'I') 'N' 'N') 'z' 'C'
  ⟨demands,forbid fixed '0' 'S'⟩

theorem countNarrow : Measured narrowCut ⟨19440,2160,0,0⟩ := by
  apply original middle (by decide +kernel)
  intro p e k
  simp only [narrowCut,middle,allRequired,noO,absentAll,← restrictedToRaw,
    restricted (s := 'A') (by decide +kernel)]
  grind

theorem countEarly : Measured earlyCut ⟨240,0,0,0⟩ := by
  apply original beginning (by decide +kernel)
  intro p e k
  simp only [earlyCut,narrowCut,beginning,middle,allRequired,noO,absentAll,← restrictedToRaw,
    restricted (s := 'A') (by decide +kernel),
    restricted (s := '[') (by decide +kernel)]
  grind

theorem endingSpec (p e startsS : Bool) (k : Key Char) :
    (p = false ∧ marks (endingAt e startsS).needs (endingAt e startsS).supply k) ↔
    (lateCut p e k ∧ k 'A' = if startsS then 'S' else 'L') := by
  simp only [lateCut,endingAt,allRequired,noO,absentAll,← restrictedToRaw,
    restricted (s := 'A') (by decide +kernel),
    restricted (s := 'E') (by decide +kernel),
    restricted (s := 'N') (by decide +kernel),
    restricted (s := 'z') (by decide +kernel),
    forbidden (s := '0') (by decide +kernel)]
  grind

theorem countLateNarrow : Measured lateNarrow ⟨6,0,0,0⟩ :=
  original (fun e => endingAt e true) (by decide +kernel) (fun p e => endingSpec p e true)

theorem countLateL : Measured (fun p e k => lateCut p e k ∧ k 'A' = 'L') ⟨24,0,0,0⟩ :=
  original (fun e => endingAt e false) (by decide +kernel) (fun p e => endingSpec p e false)

theorem countLate : Measured lateCut ⟨30,0,0,0⟩ := by
  apply (countLateL.add countLateNarrow (by unfold lateNarrow;intros;grind)).cast
  intro p e k
  unfold lateNarrow
  constructor
  · rintro (m|m) <;> exact m.1
  intro m
  rcases Form.front m.1.1.1 with a|a|a
  · exact .inl ⟨m,a⟩
  · exact (m.2.2.2.2.2 (List.mem_map.mpr ⟨'A',by decide +kernel,a⟩)).elim
  exact .inr ⟨m,a⟩

end Zodiac.Census
