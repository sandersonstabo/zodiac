import Zodiac.Amend.Second

namespace Zodiac.Amend

open Rotation Runs Counting Window Inverse Terms Projection
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 58000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

namespace Form

variable {u : Form} {q d : Char} {i₁ i₂ : Nat} {hasH : Bool}

theorem missing (b : base pad extend k) (nd : openD extend k) (no : 'C' ∉ signs.map k) :
    replaceAt pad extend false 3 (z13.map k) := by
  have single : 'C' ∈ lone pad := by cases pad <;> decide +kernel
  apply realizeJoined (i := 3) (b := 'E') (t := 11) (hasH := true)
    b nd single no (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)
  rcases front b with a|a|a
  case' inl => refine ⟨missingLany0,17,a.symm,rfl,by rw [a];exact missingLany0Checked,by decide +kernel,?_⟩
  case' inr.inl => refine ⟨missingOany0,17,a.symm,rfl,by rw [a];exact missingOany0Checked,by decide +kernel,?_⟩
  case' inr.inr => refine ⟨missingSany0,19,a.symm,rfl,by rw [a];exact missingSany0Checked,by decide +kernel,?_⟩
  all_goals
    intro d
    refine ⟨⟨by decide +kernel,?_⟩,⟨by rw [List.length_set];decide +kernel,?_⟩⟩
    · first | rfl | (change ['R','A','D','I','A','N',k 'A'] = angle; rw [a];rfl)
    rfl

theorem crossingM (b : base pad extend k) (nd : openD extend k)
    (early : k 'M' = 'H' ∧ k '[' = 'N') : replaceAt pad extend false 2 (z13.map k) := by
  obtain ⟨q,m,no⟩ := loneExists b (.inl early)
  have n : k 'A' ≠ 'C' := fun eq => (by decide +kernel : 'C' ∉ long) (eq ▸ b.2)
  apply realizeJoined (i := 2) (b := k 'A') (t := 6) (hasH := true)
    b nd m no (by decide +kernel) (sizes pad b.2).1 n (by simp)
  rcases front b with a|a|a
  case' inl => refine ⟨earlyLany0,17,a.symm,rfl,by rw [a];exact earlyLany0Checked,by decide +kernel,?_⟩
  case' inr.inl => refine ⟨earlyOany0,17,a.symm,rfl,by rw [a];exact earlyOany0Checked,by decide +kernel,?_⟩
  case' inr.inr => refine ⟨earlySany0,19,a.symm,rfl,by rw [a];exact earlySany0Checked,by decide +kernel,?_⟩
  all_goals
    intro d
    refine ⟨⟨by decide +kernel,?_⟩,⟨by rw [List.length_set];decide +kernel,?_⟩⟩
    · first | rfl | (change ['R','A','D','I','A','N',k 'A'] = angle; rw [a];rfl)
    change ['I',k '[',k 'A',k 'M','E','S'] = ['I','N',k 'A','H','E','S']
    rw [early.1,early.2]

theorem crossingE (b : base pad extend k) (nd : openD extend k)
    (late : k 'E' = 'H' ∧ k 'N' = 'E' ∧ k 'z' = 'S') : replaceAt pad extend false 2 (z13.map k) := by
  obtain ⟨q,m,no⟩ := loneExists b (.inr ⟨late.1,late.2.2⟩)
  have n : k 'A' ≠ 'C' := fun eq => (by decide +kernel : 'C' ∉ long) (eq ▸ b.2)
  apply realizeJoined (i := 2) (b := k 'A') (t := 23) (hasH := true)
    b nd m no (by decide +kernel) (sizes pad b.2).1 n (by simp)
  rcases front b with a|a|a
  case' inl => refine ⟨lateLany0,16,a.symm,rfl,by rw [a];exact lateLany0Checked,by decide +kernel,?_⟩
  case' inr.inl => refine ⟨lateOany0,16,a.symm,rfl,by rw [a];exact lateOany0Checked,by decide +kernel,?_⟩
  case inr.inr =>
    exact ((by decide +kernel : 'A' ≠ 'z') (simpleOf b.1.2.1 _ (by decide +kernel) _
      (by decide +kernel) (a.trans late.2.2.symm))).elim
  all_goals
    intro d
    refine ⟨⟨by decide +kernel,rfl⟩,⟨by rw [List.length_set];decide +kernel,?_⟩⟩
    change ['I','N',k 'A',k 'E',k 'N',k 'z'] = ['I','N',k 'A','H','E','S']
    rw [late.1,late.2.1,late.2.2]

end Form

end Zodiac.Amend
