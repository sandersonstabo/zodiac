import Zodiac.Window.Draws

namespace Zodiac.Window

open Rotation Runs Counting

set_option maxRecDepth 8192
set_option maxHeartbeats 65000000
set_option synthInstance.maxSize 2048

theorem pairTotals : PairTotals := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have h := drawsTotal false false
    have eq : total false false (loneValue false) = 4252469760 := by decide +kernel
    rwa [eq] at h
  · have h := drawsTotal false true
    have eq : total false true (loneValue false) = 1684126080 := by decide +kernel
    rwa [eq] at h
  · have h := drawsTotal true false
    have eq : total true false (loneValue true) = 63518374080 := by decide +kernel
    rwa [eq] at h
  · have h := drawsTotal true true
    have eq : total true true (loneValue true) = 20100407040 := by decide +kernel
    rwa [eq] at h
  · have h := forcedTotal false false
    have eq : amount false false (choice false) = 508032 := by decide +kernel
    rwa [eq] at h
  · have h := forcedTotal false true
    have eq : amount false true (choice false) = 175392 := by decide +kernel
    rwa [eq] at h
  · have h := forcedTotal true false
    have eq : amount true false (choice true) = 0 := by decide +kernel
    rwa [eq] at h
  · have h := forcedTotal true true
    have eq : amount true true (choice true) = 0 := by decide +kernel
    rwa [eq] at h

end Zodiac.Window
