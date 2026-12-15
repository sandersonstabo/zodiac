import Zodiac.Completion.Equivalence

namespace Zodiac.Completion

open Misprint Rotation

variable {p : Placement} {f : Copy} {k g : Key Char} {a n u v : Char}

theorem oldOnly (hp : layout p) (h : Realized p f k) (c : Char) (seen : c ∈ z13)
    (used : k c = 'F' ∨ k c = 'M') : c = 'N' := by
  have list : ∀ s ∈ z13, s = 'N' ∨ s = '0' ∨
      ∃ x ∈ fixed, x.1 = s ∧ x.2 ≠ 'F' ∧ x.2 ≠ 'M' := by decide +kernel
  rcases list c seen with e|e|⟨x,hx,eq,ne,nm⟩
  · exact e
  · subst c
    have zero : k '0' = 'E' := (outerCircles hp h).1 ▸ shortLetters h.1 (5,'E') (by decide)
    simp [zero] at used
  · rw [← eq,(stable h.1 hp h.2 x hx).1] at used
    exact False.elim (used.elim ne nm)

theorem stocked (ok : possible p) (h : Realized p f k) (aligned : Agrees p g f k)
    (inside : Within f k) : Stock p g := by
  by_cases r : Reserve p
  · exact .inl r
  have same (c : Char) (seen : c ∈ observed) (used : k c = 'F' ∨ k c = 'M') :
      c = 'N' ∨ Stock p g := by
    rcases (inventoryFacts p (survivor ok)).2.2 c seen r with x | y
    · exact .inl (oldOnly (permitted ok) h c x used)
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp y
    have value : g c = k c := by
      rw [← eq]
      exact (aligned i hi).symm.trans (canonical _ (permitted ok) _ _ h i hi)
    have nonempty : Stream p g (k c) ≠ [] := by
      have seenC : c ∈ Stream p g (k c) := represented (List.mem_map.mpr ⟨i,hi,eq⟩) value
      exact fun no => by simp [no] at seenC
    rcases used with u|u
    · exact .inr (.inr (.inl (u ▸ nonempty)))
    · exact .inr (.inr (.inr (u ▸ nonempty)))
  have r3 : k (f 3) = 'F' := shortLetters h.1 (3,'F') (by decide)
  have r11 : k (f 11) = 'M' := shortLetters h.1 (11,'M') (by decide)
  rcases same (f 3) (inside 3 (by decide)).1 (.inl r3) with a|done
  · rcases same (f 11) (inside 11 (by decide)).1 (.inr r11) with b|done
    · rw [a] at r3
      rw [b,r3] at r11
      contradiction
    · exact done
  · exact done

theorem available (ok : possible p) (stock : Stock p g) (left : Left p g k a n u v)
    (i : Nat) (hi : i ∈ short ++ long) : draft p a n u v i ∈ observed := by
  rcases List.mem_append.mp hi with x|y
  · have printed : short.map (draft p a n u v) =
        ['A','E',u,'z','0','K','0','M','0','[',v,a,n] := by rfl
    have mem := List.mem_map_of_mem (f := draft p a n u v) x
    rw [printed] at mem
    have ha := left.inA
    have hn := left.inN
    obtain ⟨hu,hv⟩ := left.pair.bound stock
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h|h|h|h|h|h|h|h|h|h|h
    all_goals rw [h]
    all_goals first | assumption | decide
  · rw [rightDraft i y]
    exact ((inventoryFacts _ (survivor ok)).2.1 i y).1

theorem restricted : Restricted := by
  intro p ok g
  constructor
  · rintro ⟨f,k,h,same,inside⟩
    refine ⟨necessaryTest ok ⟨f,k,h,same⟩,stocked ok h same inside,?_⟩
    intro i hi
    rw [← same i hi]
    exact (inside _ (List.mem_append_right _ hi)).2
  · rintro ⟨t,stock,upper⟩
    obtain ⟨k,a,n,u,v,left⟩ := makeLeft ok t
    let f := draft p a n u v
    obtain ⟨h,aligned⟩ := realizedDraft ok t left
    refine ⟨f,k,h,aligned,?_⟩
    intro i hi
    refine ⟨available ok stock left i hi,?_⟩
    rcases List.mem_append.mp hi with x|y
    · have printed : ∀ j ∈ short, ∃ c ∈ "ABCDEFGHIJKLMNOPQRSTUVWXYZ".toList, (j,c) ∈ name :=
        by decide +kernel
      obtain ⟨c,hc,eq⟩ := printed _ x
      have read : k (f i) = c := shortLetters h.1 _ eq
      exact read.symm ▸ hc
    · exact (aligned i y).symm ▸ upper i y

end Zodiac.Completion
