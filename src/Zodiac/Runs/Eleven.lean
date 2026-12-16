import Zodiac.Runs.Distance

namespace Zodiac.Runs

open Rotation

variable {k : Key Char} {p : SizeProfile}

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 2048

theorem eleven (abc : alphabetic k) (pat : fivePattern k) (h : selected k p) : Membership k p := by
  obtain ⟨w,_,ac,ad,_,_,_,cd,_,_⟩ := pat
  have all : ∀ s ∈ z13, p (k s) = 2 → k s ∈ twoSlots p := by
    intro s seen eq
    exact List.mem_filter.mpr ⟨abc _ (List.mem_append_left _ seen),by simp [eq]⟩
  have a := all 'A' (by decide +kernel) h.1
  have c := all 'N' (by decide +kernel) h.2.1
  have d := all '0' (by decide +kernel) h.2.2.1
  refine ⟨by simp [groupLetters,ac,ad,cd],?_,?_⟩
  · intro x hx
    simp [groupLetters] at hx
    grind
  rw [w]
  by_cases b : k 'E' ∈ twoSlots p <;> by_cases e : k 'K' ∈ twoSlots p <;>
    simp [a,b,c,d,e]

theorem tightSizes : TightSizes := by
  refine ⟨?_,by decide +kernel,by decide +kernel,?_⟩
  · intro k p a t abc limit h i j r
    obtain ⟨rfl,rfl,rfl,_,cut,pat⟩ := five (interruption limit h) r
    have rule := needFive h cut r pat
    exact ⟨rule,eleven abc pat rule⟩
  · intro k a b
    have known : ∀ v ∈ Lapses.key.map Prod.snd, early v = 2 → late v ≠ 2 := by decide +kernel
    have mem : k 'A' ∈ Lapses.key.map Prod.snd := by
      apply List.count_pos_iff.mp
      change 0 < early (k 'A')
      rw [a.1]
      decide
    exact known _ mem a.1 b.1

end Zodiac.Runs
