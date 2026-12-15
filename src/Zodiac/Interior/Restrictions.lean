import Zodiac.Interior.Predecessor

namespace Zodiac.Interior

open Rotation Alphabet Clues

def Gate (k : Key Char) (q : Mark) :=
  (q.1 ∈ z13 → k q.1 = q.2) ∧
    (q.1 ∈ z32.take 7 → (∃ i ∈ three, k i = k '[') → q.2 ≠ k '[') ∧
    ∀ i ∈ single, k i = q.2 → NoDouble [i,q.1]

instance (k : Key Char) (q : Mark) : Decidable (Gate k q) := by unfold Gate; infer_instance

def CheckKey (k : Key Char) :=
  Free k ∧ ObeysTriples k ∧ ∀ j ∈ Rotation.old, PairRule (group k (k j))

instance (k : Key Char) : Decidable (CheckKey k) := by
  unfold CheckKey Free ObeysTriples
  infer_instance

def CheckMasks (k : Key Char) (shortlist : List Mask) :=
  ∀ m ∈ options, (∀ q ∈ m, Gate k q) → admissible m → m ∈ shortlist

instance (k : Key Char) (ms : List Mask) : Decidable (CheckMasks k ms) := by
  unfold CheckMasks
  infer_instance

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem eligible {k : Key Char} (checked : CheckKey k) : Extendable k ∧ Free k := by
  refine ⟨?_,checked.1⟩
  apply (extends_over (pool := Partial.alphabet) (by decide +kernel) (by decide +kernel)).mpr
  refine ⟨solo_iff.mpr ?_,checked.2.1⟩
  intro a
  by_cases seen : ∃ j ∈ Rotation.old, k j = a
  · obtain ⟨j,hj,rfl⟩ := seen
    exact checked.2.2 j hj
  intro i hi
  exact False.elim (seen ⟨i,(List.mem_filter.mp hi).1,(mem_group.mp hi).2⟩)

theorem inside : ∀ m ∈ options, ∀ q ∈ m, q.1 ∈ z32 := by decide +kernel

theorem gate {k : Key Char} {m : Mask} (hm : m ∈ options) (ok : CanUse k m) :
    ∀ q ∈ m, Gate k q := by
  obtain ⟨other,valid,same,agrees⟩ := ok
  intro q hq
  have seen := inside m hm q hq
  refine ⟨fun hx => (same _ hx).symm.trans (agrees _ hq),?_,?_⟩
  · rintro start ⟨j,hj,h⟩ eq
    have a : j ∈ z13 := (show three ⊆ z13 by decide +kernel) hj
    have b := same '[' (by decide +kernel)
    exact predecessor other valid j hj ((same _ a).trans (h.trans b.symm)) q.1 start
      ((agrees _ hq).trans (eq.trans b.symm))
  · intro i hi eq
    have a : i ∈ z13 := (show single ⊆ z13 by decide +kernel) hi
    exact no_double valid q.2 _ (by simp [(same _ a).trans eq,agrees _ hq])
      (by simp [List.cons_subset,a,seen])

theorem restrict {k : Key Char} {ms : List Mask} (eligibleK : CheckKey k)
    (masks : CheckMasks k ms) : Restrict k ms := by
  obtain ⟨ext,free⟩ := eligible eligibleK
  refine ⟨ext,free,?_⟩
  intro m hm ok
  apply masks m hm (gate hm ok)
  obtain ⟨other,valid,_,agrees⟩ := ok
  exact mask_ok valid agrees fun q hq => List.mem_append_right _ (inside _ hm q hq)

theorem one : Restrict k₁ choices₁ := by
  apply restrict <;> decide +kernel

theorem two : Restrict k₂ choices₂ := by
  apply restrict <;> decide +kernel

theorem threeCases : Restrict k₃ choices₃ := by
  apply restrict <;> decide +kernel

theorem fourCases : Restrict k₄ choices₄ := by
  apply restrict <;> decide +kernel

theorem restrictions : Restrictions := ⟨one,two,threeCases,fourCases⟩

end Zodiac.Interior
