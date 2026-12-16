import Zodiac.Ends.Blank
import Zodiac.Ends.Offset

namespace Zodiac.Ends

open Rotation Marginal Counting Profiles Intervals

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem joinND : joined.Nodup := by
  have diff : ∀ s ∈ panels, projected s 5 ≠ projected s 6 := by decide +kernel
  refine List.nodup_append.mpr ⟨groupND 5,groupND 6,?_⟩
  rintro a ha _ hb rfl
  obtain ⟨h,e⟩ := (groupIff 5 a).mp ha
  exact diff _ (panelMem.mpr h.1) (e.symm.trans ((groupIff 6 a).mp hb).2)

def both := joined.filter spaced

theorem bothIff (p : Layout) : p ∈ both ↔ admissible p ∧ aligns p ∧ spaced p := by
  rw [both,List.mem_filter,joinedIff,and_assoc]

theorem tie (p : Layout) : admissible p ∧ aligns p ∧ rules p ↔ p = original := by
  have one : joined.filter rules = [original] := by decide +kernel
  rw [←(show p ∈ [original] ↔ p = original from List.mem_singleton),←one,List.mem_filter,joinedIff,and_assoc]

theorem closeTie (p : Layout) :
    admissible p ∧ aligns p ∧ narrow p.1 ∧ spaced p ∧ shortOrder p ↔ p = original := by
  have facts : ∀ p ∈ five, fullOrder p := fun q h => (blank.2.2.2.2.2.2.2 q h).1
  constructor
  · rintro ⟨h,f,w,a,b⟩
    have c := facts p ((fiveEq p).mp ⟨h,w,a,b⟩)
    exact (tie p).mp ⟨h,f,by simp [rules,a,b,c]⟩
  · rintro rfl
    have ok := (tie original).mpr rfl
    exact ⟨ok.1,ok.2.1,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem distinguish : Distinguish := by
  have nd : both.Nodup := joinND.filter _
  refine ⟨fun p h r k => (fitting p h r k).1,fun p h r k => (fitting p h r k).2,
    ⟨joined,joinND,by decide +kernel,joinedIff⟩,⟨both,nd,by decide +kernel,bothIff⟩,
    ⟨_,nd.filter fullOrder,by decide +kernel,?_⟩,⟨_,nd.filter shortOrder,by decide +kernel,?_⟩,
    tie,closeTie,by decide +kernel⟩
  all_goals
    intro p
    rw [List.mem_filter,bothIff,and_assoc,and_assoc]

end Zodiac.Ends
