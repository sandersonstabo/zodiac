import Zodiac.Census.Holes
import Zodiac.Census.Single

namespace Zodiac.Census

open Rotation Runs Counting Window Inverse Terms Projection Amend Omission
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

theorem countRejected : Measured rejected ⟨134226,14112,0,0⟩ := by
  have rest := countEarly.add countLate (fun _ _ _ => apartCuts)
  have no := countStuck.sub rest (fun _ _ _ x => x.elim earlySide lateSide)
  apply no.cast
  intro p e k
  constructor
  · rintro ⟨h,miss⟩
    exact ⟨(dried h.1).1,fun ready => miss ((cuts h).mp ready)⟩
  intro h
  exact ⟨forcedStuck h,fun c => h.2 ((cuts (forcedStuck h)).mpr c)⟩

theorem countReopened : Measured reopened ⟨19194,2160,0,0⟩ := by
  have rescued := countEarly.add countLateNarrow (fun _ _ _ x y => apartCuts x y.1)
  have old := countNarrow.sub rescued (by
    intro p e k
    rintro (x|⟨l,a⟩)
    · exact x.1
    exact ⟨l.1,a,l.2.2.2.2.2⟩)
  apply old.cast
  intro p e k
  constructor
  · rintro ⟨⟨h,a,o⟩,miss⟩
    refine ⟨⟨(dried h).1,?_⟩,a,h.2.1,o⟩
    intro hit
    rcases (cuts (omittedO h o)).mp hit with x|v
    · exact miss (.inl x)
    exact miss (.inr ⟨v,a⟩)
  rintro ⟨h,a,_,o⟩
  have s := forcedStuck h
  refine ⟨⟨s.1,a,o⟩,?_⟩
  rintro (x|⟨x,_⟩)
  · exact h.2 ((cuts s).mpr (.inl x))
  exact h.2 ((cuts s).mpr (.inr x))

def permittedC (pad extend : Bool) (k : Key Char) :=
  onlyC pad extend k ∧ nearby pad extend (z13.map k)

theorem countPermitted : Measured permittedC ⟨36556974,10993248,120657600,27578880⟩ := by
  apply (countOnlyC.sub countRejected (fun _ _ _ h => h.1)).cast
  intro p e k
  unfold rejected permittedC
  grind

end Zodiac.Census
