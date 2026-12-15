import Zodiac.Framed.Plans

namespace Zodiac.Framed

open Rotation Clues Partial Separators Plan

set_option synthInstance.maxSize 4096
set_option maxRecDepth 12000
set_option maxHeartbeats 35000000

def success (l r c : Word) :=
  c.Nodup ∧ List.IsInfix l (copies c 3) ∧ List.IsInfix r (copies c 3)

def certify (s : Word) :=
  let l := retain s z13
  let r := retain s z32
  success l r (l ++ r).eraseDups ∨ success l r (r ++ l).eraseDups

instance (l r c : Word) : Decidable (success l r c) := by unfold success; infer_instance
instance (s : Word) : Decidable (certify s) := by unfold certify; infer_instance

theorem certified {s : Word} (h : certify s) :
    Common (retain s z13) (retain s z32) := by
  have yes (l r c : Word) (ok : success l r c) : Common l r :=
    ⟨c,ok.1,⟨3,ok.2.1⟩,⟨3,ok.2.2⟩⟩
  exact h.elim (yes _ _ _) (yes _ _ _)

def check (t : Plan) : Prop :=
  ∀ a ∈ labels, ∀ s ∈ subsets ['E','N','z','K'],
    guard a s → permit a s t → certify (s ++ fiber (guide t) a)

instance (t : Plan) : Decidable (check t) := by unfold check; infer_instance

theorem early : check earliest := by decide +kernel
theorem withoutC : check skipC := by decide +kernel
theorem withoutH : check skipH := by decide +kernel
theorem withoutE : check skipE := by decide +kernel
theorem withC : check lastC := by decide +kernel
theorem withH : check lastH := by decide +kernel
theorem withE : check lastE := by decide +kernel

theorem checked (t : Plan) : check t := by
  cases t
  · exact early
  · exact withoutC
  · exact withoutH
  · exact withoutE
  · exact withC
  · exact withH
  · exact withE

theorem outside : ∀ s ∈ subsets ['E','N','z','K'],
    ('N' ∈ s → 'E' ∉ s) → certify s := by decide +kernel

theorem onlyLabels : ∀ t ∈ plans, values (guide t) ⊆ labels := by decide +kernel

theorem compatible {w : Reading} {t : Plan} (cap : inputs w ⊆ alphabet)
    (ok : Base w) (use : Applies w t) : Compatible (material w t) := by
  intro a
  have eq : fiber (material w t) a = fiber (marks w) a ++ fiber (guide t) a := by
    simp [fiber,material,signs]
  rw [eq]
  apply certified
  have subset := inGroup w a
  have bound := guarded cap ok a
  by_cases seen : a ∈ labels
  · exact checked t a seen _ subset bound (permitted use a)
  · have empty : fiber (guide t) a = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro c hc
      exact seen (onlyLabels t (plan_mem t) (value_iff.mpr ⟨c,fiber_iff.mp hc⟩))
    rw [empty,List.append_nil]
    exact outside _ subset (fun h => (bound.2.1 h).2)

end Zodiac.Framed
