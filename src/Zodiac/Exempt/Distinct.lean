import Zodiac.Exempt.Sufficient
import Zodiac.Overlap.Application

namespace Zodiac.Exempt

open Rotation Runs Window Inverse
open Whole (reading)
open Connected (rotates)

set_option maxRecDepth 32768
set_option maxHeartbeats 96000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {l : Links} {u v w x y z e : Word} {i j n : Nat} {a b c : Char}

def fresh (y : Word) (l : Links) (c : Char) :=
  c ∈ "N0K".toList ∧ model l y c = Overlap.replacement c

theorem origin (h : accepts l y k) (m : c ∈ z13) :
    (model l y c = k c ∧ k c ∈ y) ∨ fresh y l c := by
  have v (b : Char) (r : b ∈ z32) : value y b = k b ∧ k b ∈ y := by
    refine ⟨resolved h.1 r,?_⟩
    rw [← h.1]
    exact List.mem_map_of_mem r
  have q : ∀ s ∈ z13, s ∈ z32 ∨ s = 'N' ∨ s = '0' ∨ s = 'K' := by decide +kernel
  rcases q c m with p|rfl|rfl|rfl
  · have u : model l y c = value y c := by
      have j : ∀ d ∈ z32, d ≠ 'N' ∧ d ≠ '0' ∧ d ≠ 'K' := by decide +kernel
      obtain ⟨g,n,r⟩ := j c p
      unfold model
      split <;> first | contradiction | rfl
    rw [u]
    exact .inl (v c p)
  · by_cases t : l.left
    · left
      rw [h.2.1 t]
      simpa [model,t] using v 'L' (by decide +kernel)
    exact .inr ⟨by decide +kernel,by simp [model,t,Overlap.replacement]⟩
  · by_cases t : l.circle
    · left
      rw [h.2.2.1 t]
      simpa [model,t] using v 'P' (by decide +kernel)
    exact .inr ⟨by decide +kernel,by simp [model,t,Overlap.replacement]⟩
  by_cases t : l.last
  · left
    rw [h.2.2.2 t]
    simpa [model,t] using v 'W' (by decide +kernel)
  exact .inr ⟨by decide +kernel,by simp [model,t,Overlap.replacement]⟩

theorem distinctModel (u : reading y) (h : accepts l y k) (s : simple k) : simple (model l y) := by
  intro a m b n eq
  have unused := Overlap.unused _ (inTable u)
  rcases origin h m with ⟨v,w⟩|⟨v,w⟩ <;> rcases origin h n with ⟨p,q⟩|⟨p,q⟩
  · exact s a m b n (v.symm.trans (eq.trans p))
  · exact False.elim (unused _ p (by simpa only [← q,← eq,v] using w))
  · exact False.elim (unused _ v (by simpa only [← w,eq,p] using q))
  have j : Overlap.unique "N0K".toList Overlap.replacement := by
    unfold Overlap.unique
    decide +kernel
  exact j a v b p (w.symm.trans (eq.trans q))

theorem distinct : Distinct := by
  intro y u l e
  constructor
  · rintro ⟨k,h,s,f⟩
    exact ⟨distinctModel u h s,required h f⟩
  rintro ⟨s,p⟩
  exact ⟨_,supplies u l,s,enough u p⟩

end Zodiac.Exempt
