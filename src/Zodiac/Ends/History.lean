import Zodiac.Ends.Minimum

namespace Zodiac.Ends

open Rotation

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem oldOrder : ∀ s ∈ pieces, parity (filled s) ['['] →
    (filled s).eraseDups.drop 6 = "M[".toList →
    project (filled s).eraseDups before = "AENzKM".toList → filled s = z13 := by
  unfold parity
  decide +kernel

theorem historicalRebuild : Historical := by
  intro x
  constructor
  · rintro ⟨h,t,o⟩
    have sep := hookSeparate h t o
    obtain ⟨hp,zeros,even⟩ := h
    obtain ⟨eq,tail⟩ := fillGiven hp even zeros sep t
    obtain ⟨short,full,r,hr,ok⟩ := t
    have rev : reverseTest x r := ⟨hp,sep,hr,ok,short⟩
    have proj := (mismatch _ _ rev full).2.2.2.mp o
    rw [←eq] at hp even tail proj
    exact eq.symm.trans (oldOrder _ (pieceOrder rfl hp) even tail proj)
  · rintro rfl
    obtain ⟨⟨hp,even,zeros⟩,t⟩ := (rebuild.1 z13).mpr rfl
    exact ⟨⟨hp,zeros,paritySub even (by decide +kernel)⟩,t,by unfold follows; decide +kernel⟩

end Zodiac.Ends
