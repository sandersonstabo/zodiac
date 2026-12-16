import Zodiac.Intervals.Statements

namespace Zodiac.Intervals

open Profiles Precedence

abbrev Gap := Nat × Nat

def spaces (a : Nat) : Cells → List Gap
  | [] => [(a,32)]
  | x::xs => (a,x)::spaces (x+1) xs

def valid (a : Nat) (xs : Cells) :=
  xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, a ≤ x ∧ x < 32

def inGap (g : Gap) (r n : Nat) := g.1 ≤ r ∧ r+n ≤ g.2

def room (xs : Cells) :=
  (∃ g ∈ spaces 0 xs, g.1+19 ≤ g.2) ∨
  (∃ g ∈ spaces 0 xs, ∃ h ∈ spaces 0 xs, g ≠ h ∧ g.1+10 ≤ g.2 ∧ h.1+9 ≤ h.2)

def removeSite (xs : Cells) (x : Nat) := xs.filter (· != x)

def GapCriterion : Prop :=
  ∀ xs, valid 0 xs → xs ≠ [] → (compulsory xs ↔ ∀ x ∈ xs, ¬room (removeSite xs x))

theorem tailValid {a x : Nat} {xs : Cells} (h : valid a (x::xs)) :
    a ≤ x ∧ x < 32 ∧ valid (x+1) xs := by
  obtain ⟨u,v⟩ := h.2 x (by simp)
  obtain ⟨first,rest⟩ := List.pairwise_cons.mp h.1
  exact ⟨u,v,rest,fun y hy => ⟨first y hy,(h.2 y (by simp [hy])).2⟩⟩

theorem begins {a : Nat} {xs : Cells} {g : Gap} (h : valid a xs)
    (hg : g ∈ spaces a xs) : a ≤ g.1 := by
  induction xs generalizing a with
  | nil => simp [spaces] at hg; simp [hg]
  | cons x xs ih =>
    obtain ⟨lo,_,rest⟩ := tailValid h
    rcases List.mem_cons.mp hg with rfl|later
    · exact Nat.le_refl _
    have first := ih rest later
    omega

theorem separateGaps {a : Nat} {xs : Cells} {g k : Gap} (h : valid a xs)
    (hg : g ∈ spaces a xs) (hk : k ∈ spaces a xs) (ne : g ≠ k) :
    g.2 < k.1 ∨ k.2 < g.1 := by
  induction xs generalizing a with
  | nil =>
    simp [spaces] at hg hk
    exact False.elim (ne (hg.trans hk.symm))
  | cons x xs ih =>
    have rest := (tailValid h).2.2
    rcases List.mem_cons.mp hg with rfl|hg <;> rcases List.mem_cons.mp hk with rfl|hk
    · exact False.elim (ne rfl)
    · exact .inl (begins rest hk)
    · exact .inr (begins rest hg)
    exact ih rest hg hk

theorem locate {xs : Cells} {a : Nat} (h : valid a xs) (r n : Nat) :
    (a ≤ r ∧ r+n ≤ 32 ∧ ∀ x ∈ xs, ¬covers r n x) ↔
    ∃ g ∈ spaces a xs, inGap g r n := by
  induction xs generalizing a with
  | nil => simp [spaces,inGap]
  | cons x xs ih =>
    obtain ⟨lo,hi,rest⟩ := tailValid h
    have split : (∃ g ∈ spaces a (x::xs), inGap g r n) ↔
        inGap (a,x) r n ∨ ∃ g ∈ spaces (x+1) xs, inGap g r n := by
      simp [spaces,or_and_right,exists_or]
    rw [split,← ih rest]
    simp only [List.forall_mem_cons,inGap,covers]
    have after (hr : r+n ≤ x) : ∀ y ∈ xs, ¬(r ≤ y ∧ y < r+n) := by
      intro y hy
      have before := (rest.2 y hy).1
      omega
    constructor
    · rintro ⟨left,right,off,tail⟩
      by_cases before : r+n ≤ x
      · exact .inl ⟨left,before⟩
      exact .inr ⟨by omega,right,tail⟩
    rintro (⟨left,right⟩|⟨left,right,tail⟩)
    · exact ⟨left,by omega,by omega,after right⟩
    exact ⟨by omega,right,by omega,tail⟩

end Zodiac.Intervals
