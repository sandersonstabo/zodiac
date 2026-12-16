import Zodiac.Amend.Examples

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

def joined (k : Key Char) (extend : Bool) (q b : Char) (i t : Nat) (hasH : Bool) :=
  ∃ u : Form, ∃ r, u.nine = k 'A' ∧ u.far = false ∧ u.free (k 'A') 0 hasH ∧
    Terms.apart angle distance r t ∧ u.reads k extend q b i r t

theorem realizeJoined (base : base pad extend k) (nd : openD extend k)
    (m : q ∈ lone pad) (no : q ∉ signs.map k) (hi : i < distance.length)
    (inside : b ∈ Partial.alphabet) (diff : b ≠ atPos distance i)
    (h : hasH = false → 'H' ∉ signs.map k) (pat : joined k extend q b i t hasH) :
    replaceAt pad extend false i (z13.map k) := by
  obtain ⟨u,r,e,f,good,apart,words⟩ := pat
  have ready := fresh base nd good m no (fun ne => (ne e).elim) h (by rw [f];simp)
  exact complete ready hi inside diff apart words

theorem second (b : base pad extend k) (nd : openD extend k) (caseN : changedN pad k) :
    replaceAt pad extend false 1 (z13.map k) := by
  obtain ⟨⟨q,m,_,no⟩,nh,mC,hI⟩ := caseN
  have n : k 'A' ≠ 'N' := fun eq => (by decide +kernel : 'N' ∉ long) (eq ▸ b.2)
  apply realizeJoined (i := 1) (b := k 'A') (t := 7) (hasH := false)
    b nd m no (by decide +kernel) (sizes pad b.2).1 n (fun _ => nh)
  rcases front b with a|a|a
  case' inl => refine ⟨secondLany0,17,a.symm,rfl,by rw [a];exact secondLany0Checked,by decide +kernel,?_⟩
  case' inr.inl => refine ⟨secondOany0,17,a.symm,rfl,by rw [a];exact secondOany0Checked,by decide +kernel,?_⟩
  case' inr.inr => refine ⟨secondSany0,19,a.symm,rfl,by rw [a];exact secondSany0Checked,by decide +kernel,?_⟩
  all_goals
    intro d
    refine ⟨⟨by decide +kernel,?_⟩,⟨by rw [List.length_set];decide +kernel,?_⟩⟩
    · first | rfl | (change ['R','A','D','I','A','N',k 'A'] = angle; rw [a];rfl)
    change [k '[',k 'A',k 'M','H','E','S'] = ['I',k 'A','C','H','E','S']
    rw [mC,hI]

end Form

theorem newN : NewN := by
  intro pad extend k
  refine ⟨fun h => anew h.1 h.2,?_⟩
  rintro ⟨base,d,v⟩
  refine ⟨Form.second base d v,?_⟩
  intro yes
  exact (exactIff.mp yes).2.1.1 (List.mem_map.mpr ⟨'M',by decide +kernel,v.2.2.1⟩)

end Zodiac.Amend
