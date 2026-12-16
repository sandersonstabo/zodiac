import Zodiac.Projection.Stages

namespace Zodiac.Projection

set_option maxRecDepth 8192
set_option maxHeartbeats 26000000

theorem cardinalities : Cardinalities := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have e : draws 0 (stages false false false) = 113218560 := by decide +kernel
    exact e ▸ total false false false
  · have e : draws 0 (stages false true false) = 49533120 := by decide +kernel
    exact e ▸ total false true false
  · have e : draws 0 (stages false false true) = 88058880 := by decide +kernel
    exact e ▸ total false false true
  · have e : draws 0 (stages false true true) = 33022080 := by decide +kernel
    exact e ▸ total false true true
  · have e : draws 0 (stages true false false) = 527446080 := by decide +kernel
    exact e ▸ total true false false
  · have e : draws 0 (stages true true false) = 175815360 := by decide +kernel
    exact e ▸ total true true false
  · have e : draws 0 (stages true false true) = 410235840 := by decide +kernel
    exact e ▸ total true false true
  · have e : draws 0 (stages true true true) = 117210240 := by decide +kernel
    exact e ▸ total true true true

end Zodiac.Projection
