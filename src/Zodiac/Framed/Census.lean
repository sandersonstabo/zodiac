import Zodiac.Framed.Enumeration
import Zodiac.Framed.Classification

namespace Zodiac.Framed

open Rotation Partial Counting

def Accept (P : Framed.Reading → Prop) (w : Framed.Reading) := inputs w ⊆ alphabet ∧ P w

theorem countWords {P : Framed.Reading → Prop} {n : Nat} (h : Size (Accept P) n) :
    Size (ForWord P) n := by
  apply h.image word
  rintro ⟨a,b,c,d⟩ _ ⟨p,q,r,s⟩ _ same
  simp [word] at same
  grind

theorem combined : Size (fun w => inputs w ⊆ alphabet ∧ Base w ∧ Quick w) 271247 := by
  have ce := tailH.union tailE (by simp [allowed,LastH,LastE]; grind)
  have all := tailC.union ce (by simp [allowed,LastC,LastH,LastE]; grind)
  have join := atFront.union all (by
    intro w front late
    have good : w.n ∉ ['C','H','E'] := front.2.2
    simp [allowed,LastC,LastH,LastE] at late
    simp at good
    grind)
  exact join.transport (fun w => by simp [allowed,Quick]; grind)

theorem earlyRule (w : Framed.Reading) : Early w ↔ w.n ≠ 'C' ∧ w.n ≠ 'H' ∧ w.n ≠ 'E' := by
  change (w.n ∉ ['C','H','E']) ↔ _
  simp

theorem lastRule (w : Framed.Reading) (cap : inputs w ⊆ alphabet) (i : Nat) (lo : 14 ≤ i) (hi : i ≤ 26) :
    (FitsAt w 1 i ∧ ¬Early w) ↔ Base w ∧ Exception w i := by
  constructor
  · exact fun h => (exceptionalStart w cap h.2 _ lo hi).mp h.1
  · intro h
    have late : ¬Early w := by
      rw [earlyRule]
      simp [Exception,LastC,LastH,LastE] at h
      grind
    exact ⟨(exceptionalStart w cap late i lo hi).mpr h,late⟩

theorem transfer {P Q : Framed.Reading → Prop} {n : Nat} (h : Size P n)
    (domain : ∀ w, P w → inputs w ⊆ alphabet)
    (rule : ∀ w, inputs w ⊆ alphabet → (P w ↔ Q w)) : Size (ForWord Q) n := by
  refine countWords (h.transport ?_)
  exact fun w =>
    ⟨fun a => ⟨domain w a,(rule w (domain w a)).mp a⟩,fun h => (rule w h.1).mpr h.2⟩

theorem census : Census := by
  have rests := allBase.diff combined (by
    intro w h
    exact ⟨h.1,h.2.1,trivial⟩)
  refine ⟨transfer allBase (fun _ h => h.1) ?_,transfer atFront (fun _ h => h.1) ?_,
          transfer tailC (fun _ h => h.1) ?_,transfer tailH (fun _ h => h.1) ?_,
          transfer tailE (fun _ h => h.1) ?_,transfer combined (fun _ h => h.1) ?_,
          transfer rests (fun _ h => h.1.1) ?_⟩
  · intro w cap
    rw [(classification _ cap).1]
    simp [allowed,cap]
  · intro w cap
    rw [earliestIff cap]
    simp [allowed,cap]
  · intro w cap
    rw [lastRule w cap 26 (by decide) (by decide)]
    simp [allowed,Exception,cap]
  · intro w cap
    rw [lastRule w cap 25 (by decide) (by decide)]
    simp [allowed,Exception,cap]
  · intro w cap
    rw [lastRule w cap 24 (by decide) (by decide)]
    simp [allowed,Exception,cap]
  · intro w cap
    simp [one cap,cap]
  · intro w cap
    simp [allowed,cap,two cap,one cap]

end Zodiac.Framed
