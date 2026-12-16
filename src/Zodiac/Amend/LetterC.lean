import Zodiac.Amend.Untied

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

def beside (k : Key Char) (extend : Bool) (q : Char) :=
  ∃ u : Form, ∃ r, u.nine = k 'A' ∧ u.far = false ∧
    u.correct (k 'A') q (hidden k q) 0 false ∧ Terms.apart angle distance r 11 ∧
    u.reads k extend q q 2 r 11

theorem byL (b : base pad extend k) (no : 'L' ∉ root k) : beside k extend 'L' := by
  have start := (front b).resolve_left (distinctRoot _ no)
  rcases start with a|a <;> rcases hiddenAt b 'L' with e|e
  case' inl.inl => refine ⟨thirdOL0,17,a.symm,rfl,
    by rw [a,e]; exact thirdOL0Checked,by decide +kernel,?_⟩
  case' inl.inr => refine ⟨thirdOL1,17,a.symm,rfl,
    by rw [a,e]; exact thirdOL1Checked,by decide +kernel,?_⟩
  case' inr.inl => refine ⟨thirdSL0,19,a.symm,rfl,
    by rw [a,e]; exact thirdSL0Checked,by decide +kernel,?_⟩
  case' inr.inr => refine ⟨thirdSL1,19,a.symm,rfl,
    by rw [a,e]; exact thirdSL1Checked,by decide +kernel,?_⟩
  all_goals
    intro d
    refine ⟨⟨by decide +kernel,?_⟩,⟨by rw [List.length_set];decide +kernel,?_⟩⟩
    · first | rfl | (change ['R','A','D','I','A','N',k 'A'] = angle; rw [a];rfl)
    rfl

theorem byLetterO (b : base pad extend k) (m : k 'M' = 'O' ∨ k '[' = 'O') : beside k extend 'O' := by
  obtain ⟨e,no⟩ := zeroOrOne b _ m
  have either : k 'A' = 'L' ∨ k 'A' = 'S' := by
    have := distinctRoot _ no
    have := front b
    grind
  rcases either with a|a
  case' inl => refine ⟨thirdLO1,17,a.symm,rfl,by rw [a,e]; exact thirdLO1Checked,by decide +kernel,?_⟩
  case' inr => refine ⟨thirdSO1,19,a.symm,rfl,by rw [a,e]; exact thirdSO1Checked,by decide +kernel,?_⟩
  all_goals
    intro d
    refine ⟨⟨by decide +kernel,?_⟩,⟨by rw [List.length_set];decide +kernel,?_⟩⟩
    · first | rfl | (change ['R','A','D','I','A','N',k 'A'] = angle; rw [a];rfl)
    rfl

theorem besideC (b : base pad extend k) (nd : openD extend k) (nh : 'H' ∉ signs.map k)
    (m : q ∈ long) (no : q ∉ root k) (pat : beside k extend q) :
    replaceAt pad extend false 2 (z13.map k) := by
  obtain ⟨u,r,e,f,good,apart,words⟩ := pat
  have h := regular b nd good ⟨no,rfl,fun ne => (ne e).elim,fun _ => nh,by rw [f];simp⟩
  have ne : q ≠ 'C' := fun eq => (by decide +kernel : 'C' ∉ long) (eq ▸ m)
  exact complete h (by decide +kernel) (sizes pad m).1 ne apart words

theorem earlier (b : base pad extend k) (nd : openD extend k) (nh : 'H' ∉ signs.map k)
    (a : k 'A' = 'S') (h : k '[' = 'E') (no : 'O' ∉ root k) (away : k 'M' ≠ 'O') :
    replaceAt pad extend false 2 (z13.map k) := by
  have zero : hidden k 'O' = 0 := by simp [hidden,h,away]
  have bound : fourthSO0.correct (k 'A') 'O' 0 0 false := by rw [a];exact fourthSO0Checked
  have ready := regular b nd bound ⟨no,zero,fun ne => (ne a.symm).elim,fun _ => nh,by simp [fourthSO0]⟩
  apply complete (i := 2) (b := 'O') (r := 19) (t := 3) ready
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro d
  refine ⟨⟨by decide +kernel,?_⟩,⟨by decide +kernel,?_⟩⟩
  · change ['R','A','D','I','A','N',k 'A'] = angle
    rw [a];rfl
  change ['I','N','O','H',k '[',k 'A'] = ['I','N','O','H','E','S']
  rw [h,a]

end Form

theorem singleC : SingleC := by
  intro pad extend k
  refine ⟨ceilingC,?_⟩
  rintro ⟨b,d,⟨nh,room⟩|early|late⟩
  · have one (m : k 'M' = 'O' ∨ k '[' = 'O') :=
      Form.besideC b d nh (by decide +kernel : 'O' ∈ long) (Form.zeroOrOne b _ m).2 (Form.byLetterO b m)
    rcases room with spare|no|m|m|⟨a,h,no⟩
    · exact canTrade b d nh spare
    · exact Form.besideC b d nh (by decide +kernel : 'L' ∈ long) no (Form.byL b no)
    · exact one (.inl m)
    · exact one (.inr m)
    by_cases m : k 'M' = 'O'
    · exact one (.inl m)
    exact Form.earlier b d nh a h no m
  · exact Form.crossingM b d early
  exact Form.crossingE b d late

end Zodiac.Amend
