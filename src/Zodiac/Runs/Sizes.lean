import Zodiac.Runs.Stable

namespace Zodiac.Runs

open Rotation

variable {k : Key Char} {a b : Char} {n : Nat} {w : Word}

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 2048

theorem loopSize (nd : w.Nodup) (member : a ∈ w) : sameLength (w ++ [a]) w.length := by
  intro c hc frag
  have included : w ⊆ c := fun _ h => mem_fragment frag (List.mem_append_left _ h)
  have lo := nd.length_le_of_subset included
  have yes := List.length_pos_of_mem member
  by_cases enough : (w ++ [a]).length ≤ c.length
  · obtain ⟨p,_,period⟩ := Slots.phaseOf (by omega) frag
    have nodup := Slots.shortWord hc period enough
    exact ((List.nodup_append.mp nodup).2.2 a member a (by simp) rfl).elim
  simp at enough
  omega

theorem repeatedSizes (ok : robust k) (part : List.IsInfix w (project k a z13))
    (forced : sameLength w n) : Sizes a n := by
  have one (p : SizeProfile) (h : shortFits k p) : p a = n := by
    obtain ⟨c,nd,len,m,inside⟩ := h a
    exact len.symm.trans (forced _ nd ⟨m,part.trans inside⟩)
  exact ⟨one _ ok.1,one _ ok.2⟩

theorem identified (ok : robust k) (proj : project k a z13 = w) (forced : sameLength w n) :
    Sizes a n := repeatedSizes ok (by rw [proj]; exact ⟨[],[],by simp⟩) forced

theorem rates :
    ∀ x ∈ Partial.alphabet, (Sizes x 1 → x ∈ "CGMV".toList) ∧ ¬Sizes x 2 ∧
      (Sizes x 3 → x = 'L') ∧
      (0 < early x → 0 < late x → x ∈ "ABCDEFGHILMNOPRSTUVWY".toList) ∧
      (2 ≤ early x → 2 ≤ late x → x ≠ 'L' → x ∈ "ADEINORST".toList) := by
  unfold Sizes
  decide +kernel

theorem noTwo (abc : alphabetic k) (seen : a ∈ z13) : ¬Sizes (k a) 2 :=
  (rates _ (abc a (List.mem_append_left _ seen))).2.1

theorem noTail (abc : alphabetic k) (ok : robust k) (seen : a ∈ z13)
    (ne : a ≠ b) (tail : List.IsInfix [a,b,a] (project k (k a) z13)) : False :=
  noTwo abc seen (repeatedSizes ok tail (loopSize (w := [a,b]) (by simp [ne]) (by simp)))

theorem mTail (abc : alphabetic k) (ok : robust k) (u : Char) (ne : 'M' ≠ u)
    (h : project k (k 'M') (z13.drop 7) = ['M',u,'M']) : False := by
  apply noTail abc ok (by decide +kernel) ne
  rw [← h]
  exact ⟨project k (k 'M') (z13.take 7),[],by simp [project,← List.filter_append]⟩

end Zodiac.Runs
