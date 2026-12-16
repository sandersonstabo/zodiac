import Zodiac.Prefix.Witness

namespace Zodiac.Prefix

open Turns Partial Counting

theorem four : Four := by
  intro x hx y _
  constructor
  · rintro ⟨w,a,b,r,i,h,rfl,rfl,l⟩
    obtain ⟨_,_,_,_,q,m,_⟩ := forced _ _ _ _ _ h l
    exact ⟨q,m⟩
  rintro ⟨rfl,no⟩
  exact realize x hx no _ (by unfold cost;split <;> decide +kernel)

theorem three : Three := by
  intro x hx y _
  constructor
  · rintro ⟨w,a,b,r,i,h,rfl,rfl,l⟩
    obtain ⟨_,_,_,_,q,m,t⟩ := forced _ _ _ _ _ h (by omega)
    specialize t l
    refine ⟨q,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at t ⊢
    grind
  rintro ⟨rfl,no⟩
  have t : x ∉ ['A','I','M','N'] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at no ⊢
    grind
  exact realize x hx (fun e => no (by simp [e])) _ (by simp [cost,t])

theorem members {x y : Char} {budget : Nat} (h : can x y budget) : x ∈ alphabet ∧ y ∈ alphabet := by
  obtain ⟨w,_,_,_,_,ok,rfl,rfl,_⟩ := h
  exact ⟨ok.1.2.2.2 'E' (by decide +kernel),ok.1.2.2.2 '[' (by decide +kernel)⟩

def candidates (off : List Char) := (alphabet.filter fun x => decide (x ∉ off)).map (·,'I')

theorem classify (x y : Char) (off : List Char) (n : Nat)
    (criterion : ∀ a ∈ alphabet, ∀ b ∈ alphabet, can a b n ↔ b = 'I' ∧ a ∉ off) :
    (x,y) ∈ candidates off ↔ can x y n := by
  simp [candidates]
  constructor
  · rintro ⟨_,⟨hx,no⟩,rfl,rfl⟩
    exact (criterion _ hx 'I' (by decide +kernel)).mpr ⟨rfl,no⟩
  intro h
  obtain ⟨hx,hy⟩ := members h
  obtain ⟨e,no⟩ := (criterion x hx y hy).mp h
  exact ⟨x,⟨hx,no⟩,rfl,e.symm⟩

theorem totals : Totals := by
  refine ⟨⟨candidates ['O'],by decide +kernel,by decide +kernel,?_⟩,
    ⟨candidates ['A','I','M','N','O'],by decide +kernel,by decide +kernel,?_⟩⟩
  · rintro ⟨x,y⟩
    apply classify
    simpa only [Four,List.mem_singleton] using four
  rintro ⟨x,y⟩
  exact classify x y _ _ three

end Zodiac.Prefix
