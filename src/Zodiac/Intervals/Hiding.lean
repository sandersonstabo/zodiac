import Zodiac.Intervals.Gaps

namespace Zodiac.Intervals

open Precedence Profiles

def emptyWindows (s : Cells) :=
  ∃ p, pair 10 9 p ∧ ∀ x ∈ s, ¬meets p 10 9 x

theorem fits {xs : Cells} (h : valid 0 xs) : emptyWindows xs ↔ room xs := by
  have place {g k : Gap} {r i : Nat} (hg : g ∈ spaces 0 xs) (hk : k ∈ spaces 0 xs)
      (left : inGap g r 10) (right : inGap k i 9) (sep : apart r i 10 9) : emptyWindows xs := by
    obtain ⟨_,u,v⟩ := (locate h r 10).mpr ⟨g,hg,left⟩
    obtain ⟨_,w,z⟩ := (locate h i 9).mpr ⟨k,hk,right⟩
    exact ⟨(r,i),⟨u,w,sep⟩,fun x hx hit => hit.elim (v x hx) (z x hx)⟩
  constructor
  · rintro ⟨⟨r,i⟩,⟨u,v,s⟩,off⟩
    obtain ⟨g,hg,a,b⟩ := (locate h r 10).mp
      ⟨Nat.zero_le _,u,fun x hx hit => off x hx (.inl hit)⟩
    obtain ⟨k,hk,c,d⟩ := (locate h i 9).mp
      ⟨Nat.zero_le _,v,fun x hx hit => off x hx (.inr hit)⟩
    by_cases eq : g=k
    · subst k
      change apart r i 10 9 at s
      unfold apart at s
      exact .inl ⟨g,hg,by omega⟩
    exact .inr ⟨g,hg,k,hk,eq,by omega,by omega⟩
  rintro (⟨g,hg,w⟩|⟨g,hg,k,hk,ne,u,v⟩)
  · exact place (r:=g.1) (i:=g.1+10) hg hg ⟨by omega,by omega⟩ ⟨by omega,w⟩ (.inl (by omega))
  have order := separateGaps h hg hk ne
  exact place (r:=g.1) (i:=k.1) hg hk ⟨by omega,u⟩ ⟨by omega,v⟩ (by unfold apart; omega)

theorem gapCriterion : GapCriterion := by
  intro xs h nonempty
  have reduced (x : Nat) : valid 0 (removeSite xs x) :=
    ⟨List.Pairwise.filter _ h.1,fun y hy => h.2 y (List.mem_filter.mp hy).1⟩
  have inRest (x y : Nat) : y ∈ removeSite xs x ↔ y ∈ xs ∧ y ≠ x := by
    simp [removeSite]
  constructor
  · intro both x _ roomForTwo
    obtain ⟨p,hp,no⟩ := (fits (reduced x)).mpr roomForTwo
    obtain ⟨a,ha,b,hb,ne,u,v⟩ := both p hp
    by_cases ax : a=x
    · exact no b ((inRest x b).mpr ⟨hb,fun bx => ne (ax.trans bx.symm)⟩) v
    exact no a ((inRest x a).mpr ⟨ha,ax⟩) u
  intro no p hp
  have other (x : Nat) (hx : x ∈ xs) : ∃ y ∈ xs, y ≠ x ∧ meets p 10 9 y := by
    apply Classical.byContradiction
    intro missing
    apply no x hx
    apply (fits (reduced x)).mp
    refine ⟨p,hp,?_⟩
    intro y hy seen
    obtain ⟨mem,ne⟩ := (inRest x y).mp hy
    exact missing ⟨y,mem,ne,seen⟩
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil xs nonempty
  obtain ⟨b,hb,_,u⟩ := other a ha
  obtain ⟨c,hc,ne,v⟩ := other b hb
  exact ⟨b,hb,c,hc,Ne.symm ne,u,v⟩

end Zodiac.Intervals
