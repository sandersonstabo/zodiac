import Zodiac.Misprint.Classification
import Zodiac.Misprint.Completions

namespace Zodiac.Misprint

def forcedCount (p : Placement) := (long.filterMap (resolve p)).length

def forcedNumber (p : Placement) : Nat :=
  if p.2 = 23 then 18 else if p.1 = 20 then 20 else 19

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem counts : ∀ p ∈ survivors, forcedCount p = forcedNumber p := by decide +kernel

theorem invariant : ∀ p ∈ survivors, ∀ i ∈ long,
    shared i ≠ none → resolve p i = shared i := by decide +kernel

theorem intersection : ∀ i ∈ long,
    resolve (15,23) i = resolve (11,2) i → shared i = resolve (15,23) i := by decide +kernel

theorem commonLetters : CommonLetters := by
  intro i hi c
  constructor
  · intro always
    have must (p : Placement) (hp : possible p) : resolve p i = some c := by
      obtain ⟨claim,f,k,g,l,h,_,t,_,diff⟩ := exactLetters p hp
      have a := always p (permitted hp) f k h
      cases e : resolve p i with
      | some r => exact congrArg some ((claim f k h i hi r e).symm.trans a)
      | none => exact False.elim (diff i hi e (a.trans (always p (permitted hp) g l t).symm))
    have a := must (15,23) (by decide)
    have b := must (11,2) (by decide)
    exact (intersection _ hi (a.trans b.symm)).trans a
  · intro fixedAt p hp f k h
    have good := necessary h.1 hp h.2
    have mem : p ∈ survivors := List.mem_filter.mpr ⟨includes hp,decide_eq_true good⟩
    exact predicted hp h i hi c ((invariant _ mem i hi (by simp [fixedAt])).trans fixedAt)

end Zodiac.Misprint
