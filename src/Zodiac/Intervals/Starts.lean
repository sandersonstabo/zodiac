import Zodiac.Intervals.Spacing

namespace Zodiac.Intervals

set_option maxRecDepth 8192
set_option maxHeartbeats 110000000
set_option Elab.async false

def remaining (i : Nat) := subtotal ((List.range 32).drop i) 5 (status slots [])

theorem slice (i k : Nat) : remaining i =
    fromFirst k ((List.range 32).drop i) + remaining (i+k) := by
  unfold remaining
  rw [partialSum k ((List.range 32).drop i),List.drop_drop]

theorem addSlice (i k v w : Nat)
    (h : fromFirst k ((List.range 32).drop i) = v)
    (g : remaining (i+k) = w) : remaining i = v+w :=
  (slice i k).trans (congr (congrArg Nat.add h) g)

theorem starts0 : fromFirst 1 ((List.range 32).drop 0) = 2723 + 201377*55 := by decide +kernel

theorem starts1 : fromFirst 1 ((List.range 32).drop 1) = 3501 + 201377*26 := by decide +kernel

theorem starts2 : fromFirst 1 ((List.range 32).drop 2) = 4486 + 201377*29 := by decide +kernel

theorem starts3 : fromFirst 1 ((List.range 32).drop 3) = 5468 + 201377*32 := by decide +kernel

theorem starts4 : fromFirst 2 ((List.range 32).drop 4) = 12001 + 201377*26 := by decide +kernel

theorem starts6 : fromFirst 2 ((List.range 32).drop 6) = 10832 + 201377*124 := by decide +kernel

theorem starts8 : fromFirst 3 ((List.range 32).drop 8) = 4684 + 201377*25 := by decide +kernel

theorem starts11 : fromFirst 5 ((List.range 32).drop 11) = 1525 + 201377*37 := by decide +kernel

theorem starts16 : fromFirst 16 ((List.range 32).drop 16) = 400 + 201377*54 := by decide +kernel

theorem endCount : remaining 32 = 0 := by decide +kernel

theorem spacing : Spacing := by
  have tail16 := addSlice 16 16 (400 + 201377*54) 0 starts16 endCount
  have tail11 := addSlice 11 5 (1525 + 201377*37) 10874758 starts11 tail16
  have tail8 := addSlice 8 3 (4684 + 201377*25) 18327232 starts8 tail11
  have tail6 := addSlice 6 2 (10832 + 201377*124) 23366341 starts6 tail8
  have tail4 := addSlice 4 2 (12001 + 201377*26) 48347921 starts4 tail6
  have tail3 := addSlice 3 1 (5468 + 201377*32) 53595724 starts3 tail4
  have tail2 := addSlice 2 1 (4486 + 201377*29) 60045256 starts2 tail3
  have tail1 := addSlice 1 1 (3501 + 201377*26) 65889675 starts1 tail2
  have tail0 := addSlice 0 1 (2723 + 201377*55) 71128978 starts0 tail1
  exact counted tail0

end Zodiac.Intervals
