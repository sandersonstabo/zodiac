import Zodiac.Turns.Before
import Zodiac.Turns.Samples

namespace Zodiac.Turns

open Rotation Partial Clues Covering Counting

theorem restricted {x y : Char} {p : Spot} (h : few x y p) : earlier x y p ∨ later x y p := by
  obtain ⟨w,h,low⟩ := h
  obtain ⟨_,key,_,_,_,_,_,hook⟩ := known h
  rcases partition h low with early | late
  · obtain ⟨r,lo,hi,forced⟩ := early
    have yI : y = 'I' := hook.symm.trans (h.2.2.2 ('[','I') forced)
    refine Or.inl ⟨r,yI,(noO h low (Or.inr yI)).1,?_⟩
    rcases Nat.lt_or_ge p.2 22 with small | big
    · left
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    right
    rcases Nat.eq_or_lt_of_le big with eq | gt
    · have pair : p = (5,22) := Prod.ext r eq.symm
      exact Or.inl ⟨eq.symm,key.symm.trans (h.2.2.2 ('E','S') (by rw [pair]; decide +kernel))⟩
    have eq : p.2 = 23 := by omega
    have pair : p = (5,23) := Prod.ext r eq
    exact Or.inr ⟨eq,key.symm.trans (h.2.2.2 ('E','E') (by rw [pair]; decide +kernel))⟩
  have xI : x = 'I' := key.symm.trans (h.2.2.2 ('E','I') late.2.1)
  obtain ⟨noN,atI⟩ := forbid h low late
  exact Or.inr ⟨late.1,xI,(noO h low (Or.inl xI)).2,noN,atI⟩

theorem necessary : Necessary := by
  intro x y p h
  rcases restricted h with ⟨r,rfl,noO,_⟩ | ⟨r,rfl,noO,noN,_⟩
  · exact ⟨Or.inl ⟨r,rfl⟩,noO,by decide +kernel,by decide +kernel⟩
  exact ⟨Or.inr ⟨r,rfl⟩,by decide +kernel,noO,noN⟩

theorem construct {x y : Char} (hx : x ∈ alphabet) {p : Spot} (h : earlier x y p) :
    ∃ w, Exact w x y p ∧ both skips w ≤ threshold x p.2 := by
  rcases p with ⟨r,i⟩
  obtain ⟨rfl,rfl,avoid,allowed⟩ := h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
  exact ⟨atFive x i,byStart i (by simp; grind) x hx avoid (by grind) (by grind)⟩

theorem spots : Spots := by
  intro x hx y hy p
  refine ⟨restricted,?_⟩
  rintro (first|second)
  · obtain ⟨w,ok,le⟩ := construct hx first
    exact ⟨w,ok,Nat.le_trans le (by unfold threshold; split <;> decide +kernel)⟩
  rcases p with ⟨r,i⟩
  obtain ⟨rfl,rfl,noO,noN,mem⟩ := second
  exact ⟨atFinal y i,byEnd i mem y hy noO noN⟩

theorem criterion : Criterion := by
  intro x hx y hy
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨u,a,b,c⟩ := necessary _ _ _ h
    exact ⟨u.elim (fun j => Or.inr j.2) (fun j => Or.inl j.2),a,b,c⟩
  rintro ⟨rfl|rfl,a,b,c⟩
  · exact ⟨(24,11),(spots _ hx _ hy _).mpr (Or.inr ⟨rfl,rfl,b,c,by decide +kernel⟩)⟩
  exact ⟨(5,15),(spots _ hx _ hy _).mpr (Or.inl ⟨rfl,rfl,a,Or.inl (by decide +kernel)⟩)⟩

def pairs := (alphabet.flatMap fun a => alphabet.map fun b => (a,b)).filter fun q =>
  decide ((q.1 = 'I' ∨ q.2 = 'I') ∧ q.1 ≠ 'O' ∧ q.2 ≠ 'O' ∧ q.2 ≠ 'N')

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem count : Count := by
  refine ⟨pairs,by decide +kernel,by decide +kernel,?_⟩
  rintro ⟨x,y⟩
  simp [pairs]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,b,(criterion x a y b).mpr c⟩,
    fun ⟨a,b,c⟩ => ⟨⟨a,b⟩,(criterion x a y b).mp c⟩⟩

end Zodiac.Turns
