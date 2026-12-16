import Zodiac.Competition.Scanned

namespace Zodiac.Competition

open Rotation Partial Clues

theorem coverage : Coverage := by
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h⟩
    rfl
  intro k
  have exactKey (c : Char) (h : c ∈ z13) : assignment (extract k) c = k c := by
    rw [show z13 = ['A','E','N','z','0','K','0','M','0','[','N','A','M'] by decide +kernel] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  refine ⟨exactKey,?_,?_⟩
  · have shape : Anchors.outline = [('A','A'),('N','M'),('z','N'),('0','O'),('K','T'),('0','O'),
        ('M','N'),('0','O'),('N','M'),('A','A'),('M','N')] := by decide +kernel
    rw [shape]
    simp [marked,mismatches,Matches]
    grind
  intro t
  have upper : Multiplicity.Upper (assignment (extract k)) z13 ↔ Multiplicity.Upper k z13 :=
    ⟨fun x c hc => exactKey c hc ▸ x c hc, fun x c hc => (exactKey c hc).symm ▸ x c hc⟩
  have eq : charges (assignment (extract k)) t = charges k t := by
    obtain ⟨a,b,c,d,e,f,g⟩ := t
    rw [folded,folded]
    rfl
  have low : mismatches (assignment (extract k)) marked ≤ charges (assignment (extract k)) t := by
    rw [← totalPrice,← digitPrice]
    exact Nat.le_add_right _ _
  simp only [keys,pair,upper]
  rw [eq] at low ⊢
  grind

end Zodiac.Competition
