import Zodiac.Window.Draws

namespace Zodiac.Window

open Rotation Runs Counting

set_option maxRecDepth 8192
set_option maxHeartbeats 65000000
set_option synthInstance.maxSize 2048

theorem counts : Counts := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have h := fixedTotal false false
    have eq : amount false false (openChoice false) = 222066432 := by decide +kernel
    rwa [eq] at h
  · have h := fixedTotal false true
    have eq : amount false true (openChoice false) = 86362416 := by decide +kernel
    rwa [eq] at h
  · have h := fixedTotal true false
    have eq : amount true false (openChoice true) = 872182080 := by decide +kernel
    rwa [eq] at h
  · have h := fixedTotal true true
    have eq : amount true true (openChoice true) = 265446720 := by decide +kernel
    rwa [eq] at h
  · have h := separateTotal false false
    have eq : amount false false (fun _ => true) = 740275200 := by decide +kernel
    rwa [eq] at h
  · have h := separateTotal false true
    have eq : amount false true (fun _ => true) = 287884800 := by decide +kernel
    rwa [eq] at h
  · have h := separateTotal true false
    have eq : amount true false (fun _ => true) = 2907273600 := by decide +kernel
    rwa [eq] at h
  · have h := separateTotal true true
    have eq : amount true true (fun _ => true) = 884822400 := by decide +kernel
    rwa [eq] at h

end Zodiac.Window
