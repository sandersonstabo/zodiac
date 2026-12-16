import Zodiac.LastRow.Statements

namespace Zodiac.LastRow

open Rotation Grammar
open Inverse (atPos)

set_option maxRecDepth 32768
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 4096

variable {v w x y z t : Word} {a b c d : Char} {k : Key Char} {f g : Bool} {i j n : Nat}

open Retention

variable {α : Type} [DecidableEq α] {h : Key α}

theorem split (ok : spins (x++y) h) : Overlap.joint x y h := by
  intro b
  obtain ⟨u,nd,hf⟩ := ok b
  have e : project h b (x++y) = project h b x ++ project h b y := List.filter_append _ _
  rw [e] at hf
  exact ⟨u,nd,within ⟨[],project h b y,by simp⟩ hf,within ⟨project h b x,[],by simp⟩ hf⟩

theorem external (ok : spins (x++y) h) (out : b ∉ x) (seen : b ∈ y)
    (many : 1 < x.count a) : h a ≠ h b :=
  fun eq => Nat.not_lt_of_le (unaccompanied (split ok) out seen eq) many

def rest := (bottom true).drop 1

theorem endExclusion : EndExclusion := by
  intro r p u hs
  have ok : spins ((r++['9'])++rest) u := by
    rw [List.append_assoc]
    exact hs
  have n : 1 < (r++['9']).count '9' := by
    rw [List.count_append,p.count_eq]
    decide
  have missing (c : Char) (m : c ∉ z32.take 17 ++ ['9']) : c ∉ r ++ ['9'] := by
    intro h
    exact m ((p.append_right _).mem_iff.mp h)
  exact ⟨external ok (missing _ (by decide : 'j' ∉ z32.take 17 ++ ['9'])) (by decide) n,
    external ok (missing _ (by decide : 'F' ∉ z32.take 17 ++ ['9'])) (by decide) n⟩

theorem reverseBlock (ok : spins (tape f true) k) :
    k '9' ≠ k 'j' ∧ k '9' ≠ k 'F' := by
  apply endExclusion (top f) _ k ok
  cases f
  · exact List.Perm.refl _
  exact List.reverse_perm _

end Zodiac.LastRow
