import Zodiac.Reversal.Statements
import Zodiac.Direct

namespace Zodiac.Reversal

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem file : File := by
  unfold File
  decide +kernel

theorem selfInverse : SelfInverse := by
  unfold SelfInverse
  decide +kernel

theorem general : General := by
  intro α a b x y
  rw [← direct]
  constructor
  · rintro ⟨key,hx,hy⟩
    refine ⟨key,fun i => ?_,fun j => ?_⟩
    · have h := hx (move a.val i)
      rw [(selfInverse.1 a).2 i] at h
      exact h
    · have h := hy (move b.val j)
      rw [(selfInverse.2 b).2 j] at h
      exact h
  · rintro ⟨key,hx,hy⟩
    refine ⟨key,fun i => ?_,fun j => ?_⟩
    · rw [hx,Function.comp_apply,(selfInverse.1 a).2 i]
    · rw [hy,Function.comp_apply,(selfInverse.2 b).2 j]

theorem first : First := by
  intro α x y
  exact general 0 0 x y

theorem alternative : Alternative := by
  intro α y
  have h0 : LongRules (y ∘ move 0) ↔ y 3 = y 24 ∧ y 2 = y 31 ∧ y 5 = y 13 := Iff.rfl
  have h1 : LongRules (y ∘ move 1) ↔ y 2 = y 22 ∧ y 1 = y 31 ∧ y 5 = y 13 := Iff.rfl
  have h2 : LongRules (y ∘ move 2) ↔ y 1 = y 20 ∧ y 0 = y 31 ∧ y 5 = y 13 := Iff.rfl
  constructor
  · rintro ⟨b,hb⟩
    have cases : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by omega
    rcases cases with h | h | h
    · rw [h,h0] at hb
      exact ⟨hb.2.2,Or.inl ⟨hb.1,hb.2.1⟩⟩
    · rw [h,h1] at hb
      exact ⟨hb.2.2,Or.inr (Or.inl ⟨hb.1,hb.2.1⟩)⟩
    · rw [h,h2] at hb
      exact ⟨hb.2.2,Or.inr (Or.inr ⟨hb.1,hb.2.1⟩)⟩
  rintro ⟨h,⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩⟩
  · exact ⟨0,h0.mpr ⟨a,b,h⟩⟩
  · exact ⟨1,h1.mpr ⟨a,b,h⟩⟩
  · exact ⟨2,h2.mpr ⟨a,b,h⟩⟩

end Zodiac.Reversal
