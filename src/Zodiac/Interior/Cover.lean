import Zodiac.Interior.Construct

namespace Zodiac.Interior

open Rotation Clues

theorem compatibility : Compatibility := by
  intro k p hp
  constructor
  · intro fits
    have both := necessary (geometry _ hp).2.1 fits
    exact ⟨both.1,both.2,ready hp fits⟩
  rintro ⟨ext,free,ok⟩
  exact construct hp ext free ok

theorem select (k : Key Char) : ∃ p ∈ plans, Ready k p := by
  by_cases hd : Ready k d
  · exact ⟨d, by simp [plans],hd⟩
  by_cases hh : Ready k h
  · exact ⟨h, by simp [plans],hh⟩
  by_cases hc : Ready k c
  · exact ⟨c, by simp [plans],hc⟩
  refine ⟨rs,by simp [plans],?_⟩
  have ht : three = ['E','z','K'] := by decide +kernel
  have ed : d.avoid = ['D'] := rfl
  have eh : h.avoid = ['H'] := rfl
  have ec : c.avoid = ['C'] := rfl
  have er : rs.avoid = ['R','S'] := rfl
  simp [Ready,ht,ed,eh,ec,er] at hd hh hc ⊢
  have distinct : 'D' ≠ 'H' ∧ 'D' ≠ 'C' ∧ 'D' ≠ 'R' ∧ 'D' ≠ 'S' ∧
      'H' ≠ 'C' ∧ 'H' ≠ 'R' ∧ 'H' ≠ 'S' ∧ 'C' ≠ 'R' ∧ 'C' ≠ 'S' := by decide +kernel
  have seen (a : Char) (ha : k 'E' ≠ a → k 'z' ≠ a → k 'K' = a) :
      k 'E' = a ∨ k 'z' = a ∨ k 'K' = a := by
    by_cases he : k 'E' = a
    · exact .inl he
    by_cases hz : k 'z' = a
    · exact .inr (.inl hz)
    exact .inr (.inr (ha he hz))
  have ld := seen _ hd
  have lh := seen _ hh
  have lc := seen _ hc
  grind (branches := 256)

theorem four : Four := by
  intro k
  constructor
  · rintro ⟨ext,free⟩
    obtain ⟨p,hp,ok⟩ := select k
    exact ⟨p,hp,construct hp ext free ok⟩
  rintro ⟨p,hp,fits⟩
  exact necessary (geometry _ hp).2.1 fits

theorem characterization : Characterization := by
  intro k
  constructor
  · intro both
    obtain ⟨p,hp,fits⟩ := (four _).mp both
    exact ⟨p.mask,(geometry _ hp).1,(geometry _ hp).2.1,fits⟩
  rintro ⟨m,_,outer,fits⟩
  exact necessary outer fits

theorem read {k : Key Char} {s w : Word} (size : w.length ≤ s.length)
    (matching : Matches k (s.zip w)) : (s.map k).take w.length = w := by
  induction w generalizing s with
  | nil => simp
  | cons x xs ih =>
    cases s with
    | nil => simp at size
    | cons y ys =>
      simp only [Matches, List.zip_cons_cons,List.forall_mem_cons] at matching
      simp [matching.1,ih (by simpa using size : xs.length ≤ ys.length) matching.2]

theorem templates : ∀ p ∈ plans, ∃ i ∈ [10,11,13], ∃ w ∈ [radians ++ inches,inches ++ radians],
    p.mask = (z32.drop i).zip w ∧ w.length = 13 ∧ w.length ≤ (z32.drop i).length := by
  decide +kernel

theorem adjacent : Adjacent := by
  intro k ext free
  obtain ⟨p,hp,other,valid,same,matching⟩ := (four _).mp ⟨ext,free⟩
  obtain ⟨i,hi,w,hw,eq,n,size⟩ := templates p hp
  refine ⟨other,valid,same,i,hi,?_⟩
  rw [eq] at matching
  rw [← List.map_drop,← n,read size matching]
  exact hw

end Zodiac.Interior
