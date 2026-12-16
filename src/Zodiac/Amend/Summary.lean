import Zodiac.Amend.Ending
import Zodiac.Amend.Three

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

theorem anyLate (b : base pad extend k) (d : openD extend k) (l : lateH pad extend k)
    (free : room pad k) : replaceAt pad extend false 3 (z13.map k) := by
  obtain ⟨q,m,_,no⟩ := free
  have useLast {u : Form} {j : Nat} (choice : u.free (k 'A') j true)
      (hit : 'S' ≠ k 'A' → hidden k 'S' = j) (same : u.nine = 'S') (far : u.far = true)
      (part : ∀ w, ((u.assemble k extend q w).drop 14).take 7 = angle)
      (len : (u.segment k q).length = 25) : replaceAt pad extend false 3 (z13.map k) := by
    have key : u.nine ≠ k 'A' → u.nine ∉ root k ∧ hidden k u.nine = j := by
      rw [same]
      exact fun ne => ⟨noS l ne,hit ne⟩
    exact lastUnit b l (fresh b d choice m no key (by simp) (fun _ => l.1)) same far part len
  rcases front b with a|a|a
  · rcases hiddenAt b 'S' with v|v
    · exact useLast (u := lastLany0) (j := 0) (by rw [a];exact lastLany0Checked)
        (fun _ => v) rfl rfl (fun _ => rfl) rfl
    · exact useLast (u := lastLany1) (j := 1) (by rw [a];exact lastLany1Checked)
        (fun _ => v) rfl rfl (fun _ => rfl) rfl
  · rcases hiddenAt b 'S' with v|v
    · exact useLast (u := lastOany0) (j := 0) (by rw [a];exact lastOany0Checked)
        (fun _ => v) rfl rfl (fun _ => rfl) rfl
    · exact useLast (u := lastOany1) (j := 1) (by rw [a];exact lastOany1Checked)
        (fun _ => v) rfl rfl (fun _ => rfl) rfl
  exact useLast (u := lastSany0) (j := 0) (by rw [a];exact lastSany0Checked)
    (fun ne => (ne a.symm).elim) rfl rfl (fun _ => rfl) rfl

theorem fixedLate (b : base pad extend k) (d : openD extend k) (l : lateH pad extend k)
    (gone : ¬ room pad k) : replaceAt pad extend false 3 (z13.map k) := by
  have useLast {u : Form} {q : Char} (choice : u.correct (k 'A') q 0 0 true)
      (no : q ∉ root k) (same : u.nine = 'S') (far : u.far = true)
      (part : ∀ w, ((u.assemble k extend q w).drop 14).take 7 = angle)
      (len : (u.segment k q).length = 25) : replaceAt pad extend false 3 (z13.map k) := by
    have key : u.nine ≠ k 'A' → u.nine ∉ root k ∧ hidden k u.nine = 0 := by
      rw [same]
      exact fun ne => ⟨noS l ne,hiddenZero b l gone (by decide +kernel)⟩
    have hit := hiddenZero b l gone choice.2.2.1
    have ready := regular b d choice ⟨no,hit,key,by simp,fun _ => l.1⟩
    exact lastUnit b l ready same far part len
  rcases l.2.2.2.2.2.2.resolve_left gone with no|no <;> rcases front b with a|a|a
  · exact (distinctRoot _ no a).elim
  · exact useLast (u := lastOL0) (by rw [a];exact lastOL0Checked) no rfl rfl (fun _ => rfl) rfl
  · exact useLast (u := lastSL0) (by rw [a];exact lastSL0Checked) no rfl rfl (fun _ => rfl) rfl
  · exact useLast (u := lastLO0) (by rw [a];exact lastLO0Checked) no rfl rfl (fun _ => rfl) rfl
  · exact (distinctRoot _ no a).elim
  · exact useLast (u := lastSO0) (by rw [a];exact lastSO0Checked) no rfl rfl (fun _ => rfl) rfl

end Form

theorem singleH : SingleH := by
  intro pad extend k
  refine ⟨ceilingH,?_⟩
  rintro ⟨b,d,no|l⟩
  · exact Form.missing b d no
  by_cases g : room pad k
  · exact Form.anyLate b d l g
  exact Form.fixedLate b d l g

theorem fullRule : FullRule := by
  intro pad extend k
  rw [threeSuffice, singleD, singleC, singleH]
  grind

end Zodiac.Amend
