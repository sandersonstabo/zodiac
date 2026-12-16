import Zodiac.Ends.Historical

namespace Zodiac.Ends

open Rotation Counting

abbrev Rule := Nat → Char → Bool

def compliant (f : Rule) (i : Nat) (x : Word) :=
  ∀ j ∈ List.range x.length, f (i+j) (x.getD j ' ') = true

def startsFor (f : Rule) (i : Nat) (x : Word) := x.eraseDups.filter (f i)

def waysFor (f : Rule) (i : Nat) (x : Word) : Nat → Nat
  | 0 => 1
  | n+1 => ((startsFor f i x).map fun a => waysFor f (i+1) (x.erase a) n).sum

theorem headRule (f : Rule) (i : Nat) (a : Char) (s : Word) :
    compliant f i (a::s) ↔ f i a = true ∧ compliant f (i+1) s := by
  constructor
  · intro h
    refine ⟨h 0 (by simp),fun j hj => ?_⟩
    have q := h (j+1) (by simpa using hj)
    rw [show i+(j+1) = i+1+j by omega] at q
    exact q
  · rintro ⟨c,h⟩ j hj
    cases j with
    | zero => exact c
    | succ j =>
      rw [show i+(j+1) = i+1+j by omega]
      exact h j (by simpa using hj)

theorem countWays (f : Rule) (i : Nat) (x : Word) (n : Nat) (h : x.length = n) :
    Size (fun w => List.Perm w x ∧ compliant f i w) (waysFor f i x n) := by
  induction n generalizing i x with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp h
    apply (Size.single ([] : Word)).transport
    intro w
    constructor
    · rintro rfl
      exact ⟨.refl _,by simp [compliant]⟩
    · rintro ⟨p,_⟩
      exact (List.length_eq_zero_iff.mp p.length_eq).symm
  | succ n ih =>
    let cand := startsFor f i x
    let group := fun a (w : Word) => ∃ t, (List.Perm t (x.erase a) ∧ compliant f (i+1) t) ∧ a::t = w
    have nd : cand.Nodup := List.filter_sublist.nodup (distinctFirst x)
    have choice : ∀ c, c ∈ cand ↔ c ∈ x ∧ f i c = true := by simp [cand,startsFor]
    have part (a : Char) (ha : a ∈ cand) : Size (group a) (waysFor f (i+1) (x.erase a) n) := by
      have len : (x.erase a).length = n := by rw [List.length_erase_of_mem ((choice a).mp ha).1,h]; rfl
      exact (ih (i+1) (x.erase a) len).image (List.cons a)
        (fun _ _ _ _ eq => (List.cons.inj eq).2)
    have sum := Size.sum nd group (fun a => waysFor f (i+1) (x.erase a) n) part
      (by
        rintro a _ b _ _ ⟨_,_,rfl⟩ ⟨_,_,eq⟩
        exact (List.cons.inj eq).1.symm)
    rw [waysFor]
    apply sum.transport
    intro w
    constructor
    · rintro ⟨a,ha,t,⟨p,c⟩,rfl⟩
      obtain ⟨m,ok⟩ := (choice a).mp ha
      exact ⟨(p.cons a).trans (List.perm_cons_erase m).symm,(headRule _ _ _ _).mpr ⟨ok,c⟩⟩
    · rintro ⟨p,c⟩
      cases w with
      | nil => have le := p.length_eq; simp [h] at le
      | cons a s =>
        have m := p.mem_iff.mp List.mem_cons_self
        have ps := (List.perm_cons a).mp (p.trans (List.perm_cons_erase m))
        obtain ⟨left,right⟩ := (headRule _ _ _ _).mp c
        exact ⟨a,(choice a).mpr ⟨m,left⟩,s,⟨ps,right⟩,rfl⟩

end Zodiac.Ends
