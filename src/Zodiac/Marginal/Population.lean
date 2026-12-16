import Zodiac.Marginal.WindowCount

namespace Zodiac.Marginal.Coincidence

open Rotation Counting

set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

theorem stocks : adequate early ∧ adequate late ∧ adequate common ∧
    total early = 57 ∧ total late = 68 ∧ total common = 54 ∧
    eligible early = "ADEFHILNORST".toList ∧ eligible late = "ABDEILNOPRSTUWY".toList ∧
    eligible common = "ADEILNORST".toList := by
  unfold adequate
  decide +kernel

theorem agree (w : Word) : admitted common w ↔ admitted early w ∧ admitted late w := by
  obtain ⟨l,r,b,_⟩ := stocks
  constructor
  · rintro ⟨v,h,⟨k,ext,eq,letters,uses⟩,hw⟩
    exact ⟨⟨v,h,⟨k,ext,eq,letters,fun a => (Nat.le_min.mp (uses a)).1⟩,hw⟩,
      ⟨v,h,⟨k,ext,eq,letters,fun a => (Nat.le_min.mp (uses a)).2⟩,hw⟩⟩
  · rintro ⟨⟨v,h,ev,rfl⟩,⟨u,_,lu,same⟩⟩
    rw [blockParameterization.2.2 _ _ same] at lu
    refine ⟨v,h,(equivalence _ b v h).mpr ?_,rfl⟩
    intro a ha
    have earlyOk := List.mem_filter.mp ((equivalence _ l v h).mp ev ha)
    have lateOk := List.mem_filter.mp ((equivalence _ r v h).mp lu ha)
    exact List.mem_filter.mpr ⟨earlyOk.1,decide_eq_true
      (Nat.le_min.mpr ⟨of_decide_eq_true earlyOk.2,of_decide_eq_true lateOk.2⟩)⟩

theorem population : Population := by
  obtain ⟨e,l,c,_,_,_,le,ll,lc⟩ := stocks
  have h₁ := formula _ e
  have h₂ := formula _ l
  have h₃ := formula _ c
  rw [le] at h₁
  rw [ll] at h₂
  rw [lc] at h₃
  exact ⟨h₁,h₂,h₃.transport agree⟩

end Zodiac.Marginal.Coincidence
