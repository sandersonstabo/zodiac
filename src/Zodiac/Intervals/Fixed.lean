import Zodiac.Intervals.Sweep

namespace Zodiac.Intervals

open Counting Profiles

set_option maxRecDepth 8192
set_option maxHeartbeats 180000000

theorem totalFixed : Size eligible 65780 := by
  have h := Profiles.choose singletons (List.nodup_range.filter _) 5
  rw [show combinations singletons.length 5 = 65780 by decide +kernel] at h
  exact h

theorem actual : eligible actualSites ∧ compulsory actualSites ∧ Size (outside actualSites) 38 := by
  refine ⟨?_,(mandatory _).mp (by decide +kernel),?_⟩
  · unfold eligible Pick
    exact ⟨by decide +kernel,rfl⟩
  have count := unitSize actualSites
  rw [show pack (avoids actualSites) units % 511 = 38 by decide +kernel] at count
  exact count

theorem passesTwo : sweep units forces singletons 5 (status units []) = 19002 := by decide +kernel

theorem passesBoth : sweep units accepts singletons 5 (status units []) = 25 := by decide +kernel

theorem fixed : Fixed := by
  refine ⟨totalFixed,?_,?_,actual⟩
  · unfold eligible
    rw [←passesTwo]
    apply (sweepResult units forces singletons (List.nodup_range.filter _)).transport
    intro xs
    simp only [forces,status,beq_iff_eq,mandatory]
  unfold eligible
  rw [←passesBoth]
  apply (sweepResult units accepts singletons (List.nodup_range.filter _)).transport
  intro xs
  rw [accepts,Bool.and_eq_true,forces,beq_iff_eq,decide_eq_true_eq]
  exact and_congr Iff.rfl (and_congr (mandatory xs) (ready xs))

end Zodiac.Intervals
