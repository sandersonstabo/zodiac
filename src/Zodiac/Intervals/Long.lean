import Zodiac.Intervals.Triangle

namespace Zodiac.Intervals

open Counting

set_option maxRecDepth 8192
set_option maxHeartbeats 40000000

theorem longBound (t n : Nat) (h : longSum 32 t (fun _ => true) = n) :
    Size (longTest 32 t) n := by
  rw [←h]
  exact (countLong 32 t (fun _ => true)).transport (fun _ => by simp)

theorem longCounts : LongCounts := by
  have actual : longTest 32 63 observedLong := by
    simp [longTest,observedLong,linked,wide,ends,distance]
  refine ⟨actual,longBound _ _ (by decide +kernel),longBound _ _ (by decide +kernel),
    longBound _ _ (by decide +kernel),?_⟩
  have order := countLong 32 63 (· == .yzx)
  rw [show longSum 32 63 (· == .yzx) = 2769 by decide +kernel] at order
  exact order.transport (fun _ => by simp)

end Zodiac.Intervals
