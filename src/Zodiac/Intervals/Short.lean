import Zodiac.Intervals.Steps

namespace Zodiac.Intervals

open Counting

set_option maxRecDepth 8192
set_option maxHeartbeats 50000000

theorem recorded : shortTest observedShort := by
  simp [shortTest,observedShort,arithmetic,linked,wide,distance,ends]

theorem allShort : Size shortTest 3276 := by
  have h := countShort (fun _ => true)
  rw [show shortSum (fun _ => true) = 3276 by decide +kernel] at h
  exact h.transport (fun _ => by simp)

theorem sameOrder : Size (fun t => shortTest t ∧ t.2.2.1 = .yxz) 308 := by
  have h := countShort (· == .yxz)
  rw [show shortSum (· == .yxz) = 308 by decide +kernel] at h
  exact h.transport (fun _ => by simp)

theorem shortCounts : ShortCounts := ⟨recorded,allShort,sameOrder⟩

end Zodiac.Intervals
