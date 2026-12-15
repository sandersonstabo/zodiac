import Zodiac.Slots.Statements

namespace Zodiac.Slots

variable {I A B : Type} {slot : I → B} {written : I → A} {keep : I → Prop}

theorem labelOf (h : Compatible slot written keep) : Labelable slot written keep := by
  classical
  let used := fun b => ∃ i, keep i ∧ slot i = b
  let label := fun b => if proof : used b then Sum.inl (written (Classical.choose proof)) else Sum.inr b
  have known : ∀ i, keep i → label (slot i) = .inl (written i) := by
    intro i hi
    have u : used (slot i) := ⟨i,hi,rfl⟩
    obtain ⟨hk,he⟩ := Classical.choose_spec u
    unfold label
    rw [dite_eq_left u, (h _ _ hk hi).mp he]
  refine ⟨label, ?_, known⟩
  intro a b eq
  by_cases ha : used a
  · obtain ⟨i,hi,rfl⟩ := ha
    by_cases hb : used b
    · obtain ⟨j,hj,rfl⟩ := hb
      rw [known i hi, known j hj] at eq
      exact (h i j hi hj).mpr (Sum.inl.inj eq)
    · rw [known i hi] at eq
      simp [label,hb] at eq
  · by_cases hb : used b
    · obtain ⟨j,hj,rfl⟩ := hb
      rw [known j hj] at eq
      simp [label,ha] at eq
    · simpa [label,ha,hb] using eq

theorem matchingCriterion : MatchingCriterion := by
  intro I A B slot written keep
  refine ⟨labelOf, ?_⟩
  rintro ⟨label,inj,good⟩ i j hi hj
  constructor
  · intro e
    exact Sum.inl.inj ((good i hi).symm.trans ((congrArg label e).trans (good j hj)))
  · intro e
    apply inj
    rw [good i hi, good j hj, e]

theorem crossLetter : CrossLetter := by
  intro I L A B letter index written keep h a l r ne
  by_cases left : ∃ i, written i = a ∧ letter i = l ∧ keep i
  · obtain ⟨i,hi,li,ki⟩ := left
    right
    intro j hj rj kj
    have eq := (h i j ki kj).mpr (hi.trans hj.symm)
    exact ne (li.symm.trans ((congrArg Prod.fst eq).trans rj))
  · left
    exact fun i hi li ki => left ⟨i,hi,li,ki⟩

theorem signBudget : SignBudget := by
  intro I A B _ _ sites slot written budget
  constructor
  · rintro ⟨actual,eq,le⟩
    refine ⟨fun i => decide (actual i = .inl (written i)), ?_, ?_⟩
    · intro i j hi hj
      simp only [decide_eq_true_eq] at hi hj
      rw [← eq i j, hi, hj, Sum.inl.injEq]
    · simpa using le
  · rintro ⟨keep,h,le⟩
    obtain ⟨label,inj,known⟩ := labelOf h
    refine ⟨fun i => label (slot i), fun i j => ⟨inj _ _, congrArg label⟩, ?_⟩
    apply Nat.le_trans _ le
    apply List.countP_mono_left
    intro i _ hi
    by_cases hk : keep i = true
    · simp [known i hk] at hi
    · simp [hk]

theorem singleNewSign : SingleNewSign := by
  intro I A _ u fresh other k a different
  by_cases used : ∃ i, u i = a
  · exact ⟨a, different, .inl used, fun _ _ => Iff.rfl⟩
  · have absent (i : I) : u i ≠ a := fun h => used ⟨i,h⟩
    refine ⟨fresh, (other k).symm, .inr rfl, ?_⟩
    intro i j
    by_cases hi : i = k <;> by_cases hj : j = k <;>
      simp [replace, hi, hj, absent, other, Ne.symm (absent j), Ne.symm (other j)]

theorem patternCost : PatternCost := by
  intro I A B _ _ sites slot u v n h
  rw [signBudget, signBudget]
  unfold SamePattern at h
  simp only [Compatible, h]

end Zodiac.Slots
