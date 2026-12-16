import Zodiac.Intervals.Windows
import Zodiac.Profiles.Subset

namespace Zodiac.Intervals

open Counting Profiles

structure State where
  once : Nat
  twice : Nat
  valid : Nat

def status (slots : List Location) (xs : Cells) : State :=
  ⟨pack (one xs) longer, pack (two xs) longer, pack (avoids xs) slots⟩

def visit (slots : List Location) (s : State) (j : Nat) : State :=
  let b := pack (fun p => contains p 10 9 j) longer
  let v := pack (fun p => !contains p 7 6 j) slots
  ⟨s.once ||| b,s.twice ||| (s.once &&& b),s.valid &&& v⟩

theorem twice (xs : Cells) (j : Nat) (new : j ∉ xs) (p : Location) :
    (two xs p || (one xs p && contains p 10 9 j)) = two (xs++[j]) p := by
  apply Bool.eq_iff_iff.mpr
  simp only [two,one,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,bne_iff_ne,
    List.mem_append,List.mem_singleton]
  constructor
  · rintro (⟨a,ha,u,b,hb,ne,v⟩ | ⟨⟨a,ha,u⟩,v⟩)
    · exact ⟨a,.inl ha,u,b,.inl hb,ne,v⟩
    exact ⟨a,.inl ha,u,j,.inr rfl,fun eq => new (eq ▸ ha),v⟩
  rintro ⟨a,ha,u,b,hb,ne,v⟩
  rcases ha with ha|rfl <;> rcases hb with hb|rfl
  · exact .inl ⟨a,ha,u,b,hb,ne,v⟩
  · exact .inr ⟨⟨a,ha,u⟩,v⟩
  · exact .inr ⟨⟨b,hb,v⟩,u⟩
  exact False.elim (ne rfl)

variable (slots : List Location)

theorem visitStatus (xs : Cells) (j : Nat) (new : j ∉ xs) :
    visit slots (status slots xs) j = status slots (xs++[j]) := by
  simp only [visit,status,joint,either,State.mk.injEq]
  refine ⟨identical _ _ _ ?_,identical _ _ _ ?_,identical _ _ _ ?_⟩
  · intro p _
    simp [one]
  · intro p _
    exact twice xs j new p
  intro p _
  simp [avoids]

theorem after (xs ys : Cells) (nd : (xs++ys).Nodup) :
    ys.foldl (visit slots) (status slots xs) = status slots (xs++ys) := by
  induction ys generalizing xs with
  | nil => simp
  | cons j ys ih =>
    have fresh : j ∉ xs := fun hj => (List.nodup_append.mp nd).2.2 j hj j (by simp) rfl
    rw [List.foldl_cons,visitStatus slots _ _ fresh,ih]
    · simp
    simpa

def sweep (slots : List Location) (allow : State → Bool) : Cells → Nat → State → Nat
  | _,0,s => (allow s).toNat
  | [],_+1,_ => 0
  | j::js,n+1,s => sweep slots allow js (n+1) s + sweep slots allow js n (visit slots s j)

theorem sweepCounts (allow : State → Bool) (js : Cells) (nd : js.Nodup) (n : Nat) (s : State) :
    Size (fun xs => Pick js n xs ∧ allow (xs.foldl (visit slots) s) = true) (sweep slots allow js n s) := by
  have base (xs : Cells) (u : State) :
      Size (fun ys => Pick xs 0 ys ∧ allow (ys.foldl (visit slots) u) = true) (sweep slots allow xs 0 u) := by
    rw [sweep]
    cases h : allow u
    · exact Size.empty (fun y => by simp +contextual [Pick,h])
    apply (Size.single []).transport
    intro y
    constructor
    · rintro rfl
      exact ⟨⟨by simp,rfl⟩,h⟩
    exact fun hy => (List.length_eq_zero_iff.mp hy.1.2).symm
  induction js generalizing n s with
  | nil =>
    cases n with
    | zero => exact base [] s
    | succ n => exact Size.empty (fun y => by simp +contextual [Pick])
  | cons a js ih =>
    cases n with
    | zero => exact base _ s
    | succ n =>
      obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp nd
      have added := (ih distinct n (visit slots s a)).image (List.cons a)
        (by intro _ _ _ _ e; exact (List.cons.inj e).2)
      have combine := (ih distinct (n+1) s).union added (by
        rintro y ⟨⟨sub,_⟩,_⟩ ⟨z,_,rfl⟩
        exact fresh (sub.subset (by simp)))
      apply combine.transport
      intro y
      constructor
      · rintro (⟨⟨sub,l⟩,ok⟩ | ⟨z,⟨⟨sub,l⟩,ok⟩,rfl⟩)
        · exact ⟨⟨sub.cons a,l⟩,ok⟩
        exact ⟨⟨sub.cons_cons a,by simp [l]⟩,ok⟩
      rintro ⟨⟨sub,l⟩,ok⟩
      rcases List.sublist_cons_iff.mp sub with h|⟨z,rfl,h⟩
      · exact .inl ⟨⟨h,l⟩,ok⟩
      exact .inr ⟨z,⟨⟨h,by simpa using l⟩,ok⟩,rfl⟩

theorem sweepResult (allow : State → Bool) (sites : Cells) (nd : sites.Nodup) :
    Size (fun xs => Pick sites 5 xs ∧ allow (status slots xs) = true)
      (sweep slots allow sites 5 (status slots [])) := by
  apply (sweepCounts slots allow sites nd 5 (status slots [])).transport
  intro xs
  apply and_congr_right
  intro h
  rw [after slots [] xs (by simpa using h.1.nodup nd),List.nil_append]

def forces (s : State) := s.twice == pack (fun _ => true) longer

def accepts (s : State) := forces s && decide (38 ≤ s.valid % 511)

end Zodiac.Intervals
