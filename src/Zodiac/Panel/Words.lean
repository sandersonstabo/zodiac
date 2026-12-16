import Zodiac.Panel.Statements

namespace Zodiac.Panel

open Rotation Counting

def Pick (xs : Word) (T : Char → Word → Prop) (w : Word) :=
  ∃ a ∈ xs, ∃ v, T a v ∧ a::v = w

def Place (xs : Word) (T : Word → Prop) := Pick xs (fun _ => T)

theorem attach {T : Word → Prop} (a : Char) {n : Nat} (step : Size T n) :
    Size (fun w => ∃ v, T v ∧ a::v = w) n :=
  step.image (List.cons a) (by simp)

theorem pick {xs : Word} (h : xs.Nodup) (T : Char → Word → Prop) (f : Char → Nat)
    (step : ∀ a ∈ xs, Size (T a) (f a)) : Size (Pick xs T) (xs.map f).sum :=
  Size.sum h (fun a w => ∃ v, T a v ∧ a::v = w) f
    (fun a ha => attach a (step _ ha))
    (by rintro a _ b _ w ⟨v,_,rfl⟩ ⟨t,_,eq⟩; exact (List.cons.inj eq).1.symm)

theorem place {T : Word → Prop} {xs : Word} {n : Nat} (h : xs.Nodup)
    (step : Size T n) : Size (Place xs T) (xs.length*n) :=
  Size.constant h (fun a w => ∃ v, T v ∧ a::v = w)
    (fun a _ => attach a step)
    (by rintro a _ b _ w ⟨v,_,rfl⟩ ⟨t,_,eq⟩; exact (List.cons.inj eq).1.symm)

def Last (z h : Word) (w : Word) := ∃ i ∈ z, ∃ j ∈ h, [i,j] = w

theorem last {z h : Word} (a : z.Nodup) (b : h.Nodup) :
    Size (Last z h) (z.length * h.length) := by
  have v := place a (place b (Size.single ([] : Word)))
  rw [Nat.mul_one] at v
  exact v.transport (by simp [Last,Place,Pick]; grind)

def LegalEnd (z h : Word) (n m : Char) (w : Word) :=
  ∃ i ∈ z, ∃ j ∈ h, (n = m ∨ i = n → j ≠ n) ∧ [i,j] = w

def limit (z h : Word) (n m : Char) :=
  if n ∈ h then if n = m then z.length else if n ∈ z then 1 else 0 else 0

def pairs (z h : Word) (n m : Char) := z.length * h.length - limit z h n m

theorem ending {z h : Word} (a : z.Nodup) (b : h.Nodup) (n m : Char) :
    Size (LegalEnd z h n m) (pairs z h n m) := by
  let Bad := fun w => ∃ i ∈ z, n ∈ h ∧ (n = m ∨ i = n) ∧ [i,n] = w
  have remove : Size Bad (limit z h n m) := by
    unfold limit
    by_cases nh : n ∈ h
    · rw [ite_eq_left nh]
      by_cases same : n = m
      · rw [ite_eq_left same]
        have v := place a (Size.single [n])
        rw [Nat.mul_one] at v
        exact v.transport (by simp [Bad,same,Place,Pick]; grind)
      rw [ite_eq_right same]
      by_cases nz : n ∈ z
      · rw [ite_eq_left nz]
        exact (Size.single [n,n]).transport (by simp [Bad,nh,same]; grind)
      rw [ite_eq_right nz]
      exact Size.empty (by simp [Bad,nh,same]; grind)
    rw [ite_eq_right nh]
    exact Size.empty (by simp [Bad,nh])
  have h0 := (last a b).diff remove (by rintro _ ⟨i,hi,v,_,rfl⟩; exact ⟨i,hi,n,v,rfl⟩)
  apply h0.transport
  intro w
  simp only [Bad,Last,LegalEnd]
  constructor
  · rintro ⟨⟨i,hi,j,hj,rfl⟩,no⟩
    exact ⟨i,hi,j,hj,fun u e => no ⟨i,hi,e ▸ hj,u,by rw [e]⟩,rfl⟩
  rintro ⟨i,hi,j,hj,ok,rfl⟩
  refine ⟨⟨i,hi,j,hj,rfl⟩,?_⟩
  rintro ⟨u,_,_,bad,eq⟩
  simp only [List.cons.injEq,and_true] at eq
  exact ok (eq.1 ▸ bad) eq.2.symm

end Zodiac.Panel
