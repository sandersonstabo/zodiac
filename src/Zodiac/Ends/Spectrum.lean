import Zodiac.Ends.Central

namespace Zodiac.Ends

open Rotation Counting

set_option maxRecDepth 8192
set_option maxHeartbeats 20000000

theorem sevenRound : ∀ s ∈ seven, chooseSeven (putSeven s) = s := by decide +kernel

theorem acceptedSeven : ∀ s ∈ seven, onlyFive s → lines (putSeven s) 6 := by
  unfold lines
  decide +kernel

theorem thirdSign : ∀ s ∈ seven, onlyFive s →
    (follows (putSeven s).eraseDups ↔ (putSeven s).getD 2 ' ' = 'N') ∧
    (fiveNear s ↔ (putSeven s).getD 2 ' ' = 'N') := by
  unfold follows
  decide +kernel

theorem certified (x : Word) (h : exactInput x) :
    chooseSeven x ∈ seven ∧ onlyFive (chooseSeven x) ∧ putSeven (chooseSeven x) = x := by
  obtain ⟨mem,eq⟩ := insideSeven _ h
  obtain ⟨r,t⟩ := h
  refine ⟨mem,?_,eq⟩
  rw [onlyFive,eq]
  exact beq_iff_eq.mpr (forced _ (inputOrder t.1) (starts (fixedEdges t).2.1) t.2.2.2.2)

theorem priorThird (x : Word) (h : exactInput x) :
    follows x.eraseDups ↔ x.getD 2 ' ' = 'N' := by
  obtain ⟨m,a,e⟩ := certified x h
  simpa only [e] using (thirdSign _ m a).1

theorem distinctSeven (f : Word → Bool) : ((seven.filter f).map putSeven).Nodup :=
  ndMap (List.filter_sublist.nodup different) (by
    intro s hs t ht eq
    rw [←sevenRound _ (List.mem_filter.mp hs).1,eq,sevenRound _ (List.mem_filter.mp ht).1])

theorem countFive : CountFive := by
  refine ⟨⟨_,distinctSeven onlyFive,?_,?_⟩,⟨_,distinctSeven fiveNear,?_,?_⟩,priorThird⟩
  · rw [List.length_map]
    decide +kernel
  · intro x
    constructor
    · intro h
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
      obtain ⟨m,a⟩ := List.mem_filter.mp hs
      exact ⟨6,acceptedSeven _ m a⟩
    · intro h
      obtain ⟨m,a,e⟩ := certified x h
      exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨m,a⟩,e⟩
  · rw [List.length_map]
    decide +kernel
  · intro x
    constructor
    · intro h
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
      obtain ⟨m,f⟩ := List.mem_filter.mp hs
      have a := (Bool.and_eq_true _ _).mp f |>.1
      obtain ⟨k,l⟩ := thirdSign s m a
      exact ⟨⟨6,acceptedSeven _ m a⟩,k.mpr (l.mp f)⟩
    · rintro ⟨h,f⟩
      obtain ⟨m,a,e⟩ := certified x h
      have key := (thirdSign _ m a).2.mpr (by rw [e]; exact (priorThird x h).mp f)
      exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨m,key⟩,e⟩

end Zodiac.Ends
