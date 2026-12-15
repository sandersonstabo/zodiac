import Zodiac.Misprint.Support

namespace Zodiac.Misprint

open Rotation

variable {p : Placement} {f : Copy} {k : Key Char}

theorem alternating (h : Correct f k p) (hp : layout p)
    (left : f 5 = '0') (right : f 9 = '0')
    (entire : long.map f = long.map original) :
    f 7 = original (eSite p) ∧ p.2 ≠ 2 := by
  have kept : f (eSite p) = original (eSite p) := List.map_inj_left.mp entire _ (e_long hp)
  have ne := (rare _ (e_long hp)).2.2
  have shifted : f 7 = original (eSite p) := by
    rcases sameE h hp left right with e|e
    · exact False.elim (ne (kept.symm.trans e))
    · exact e.trans kept
  refine ⟨shifted,?_⟩
  intro second
  have slot : eSite p = 19 := by unfold eSite; omega
  have code : f (eSite p) = 'O' := kept.trans (by rw [slot]; decide)
  have u : k '0' = 'E' := left ▸ (shortLetters h (5,'E') (by decide))
  have v : k 'O' = 'E' := code ▸ e_read h
  have common := pair_walk h u v
  rw [entire] at common
  have x : '0' ∈ retain ['0','O'] (short.map f) :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨5,by decide,left⟩,by decide⟩
  exact (show '0' ≠ 'O' by decide) (doubled common (.inr (by decide +kernel)) (.inl x))

theorem alternatives (h : Correct f k p) (hp : layout p) (count : (mistakes f).length = 4) :
    pattern p (mistakes f) ∧
    (f (eSite p) = '0' ∨ (f (eSite p) = original (eSite p) ∧ f 7 = original (eSite p))) := by
  obtain ⟨a,ha,n,hn,m,hm,e,he,perm⟩ := support h hp count
  have a' := ha
  have n' := hn
  have m' := hm
  simp at a' n' m' he
  have bounds := mem_long.mp (e_long hp)
  have left : f 5 = '0' := originalCopy (i := 5) (by decide) (by simp [perm.mem_iff]; omega)
  have right : f 9 = '0' := originalCopy (i := 9) (by decide) (by simp [perm.mem_iff]; omega)
  rcases he with rfl|rfl
  · have entire : long.map f = long.map original := by
      apply List.map_congr_left
      intro i hi
      apply originalCopy (List.mem_append_right _ hi)
      have j := mem_long.mp hi
      simp [perm.mem_iff]
      omega
    have fact := alternating h hp left right entire
    have excludes : p.1 ≥ p.2 := by
      by_cases b : p.1 < p.2
      · have z := (forced h hp count b).1
        have v := List.map_inj_left.mp entire 40 (by decide)
        rw [v,show original 40 = 'E' by decide] at z
        contradiction
      · omega
    have yes : p.2 = 11 ∨ p.2 = 12 := by
      have z := necessary h hp count
      unfold possible at z
      have w := fact.2
      omega
    exact ⟨⟨a,n,m,7,⟨ha,hn,hm,.inr ⟨rfl,yes⟩⟩,perm⟩,
      .inr ⟨List.map_inj_left.mp entire _ (e_long hp),fact.1⟩⟩
  · have center : f 7 = '0' := originalCopy (i := 7) (by decide) (by simp [perm.mem_iff]; omega)
    exact ⟨⟨a,n,m,eSite p,⟨ha,hn,hm,.inl rfl⟩,perm⟩,
      .inl ((force h 'E' 5 7 (by decide) (left.trans center.symm) _ (e_long hp) (e_read h)).trans left)⟩

theorem consistency : Consistency := fun _ hp _ _ h n => (alternatives h hp n).2

end Zodiac.Misprint
