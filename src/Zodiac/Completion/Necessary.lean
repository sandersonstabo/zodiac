import Zodiac.Completion.Basic

namespace Zodiac.Completion

open Misprint Rotation

variable {p : Placement} {f : Copy} {k g : Key Char}

theorem distinctProjection {l : Char} (no : ¬Duplicate f k l) :
    (project k l (long.map f)).Nodup := by
  unfold project
  rw [List.filter_map,List.Nodup,List.pairwise_map]
  have nd : (long.filter ((fun c => decide (k c = l)) ∘ f)).Nodup :=
    List.filter_sublist.nodup (by decide : long.Nodup)
  apply List.Pairwise.imp_of_mem _ nd
  intro i j hi hj ne eq
  obtain ⟨a,b⟩ := List.mem_filter.mp hi
  exact no ⟨i,a,j,(List.mem_filter.mp hj).1,ne,eq,of_decide_eq_true b⟩

theorem missingL (hp : layout p) (h : Realized p f k) (atEnd : p.2 = 23) :
    (project k 'L' (long.map f)).Nodup := by
  have two : f 2 = 'E' := originalCopy (i := 2) (by decide) (protectedShort h.1 hp h.2).2.2.1
  have val : k 'E' = 'L' := two ▸ shortLetters h.1 (2,'L') (by decide)
  have yes : 'E' ∈ project k 'L' (short.map f) :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨2,by decide,two⟩,decide_eq_true val⟩
  apply Slots.incomplete _ _ (h.1.2 'L') 'E' yes
  intro bad
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp (List.mem_filter.mp bad).1
  have no : i ≠ 17+p.2 := fun pos => by
    have wrong := (onlyE p hp _ _ h i hi).mpr pos
    rw [eq,val] at wrong
    contradiction
  have e := (intact hp h i hi no).symm.trans eq
  have site : ∀ j ∈ long, original j = 'E' → j = 40 := by decide +kernel
  have fixed := site _ hi e
  omega

theorem necessaryTest (ok : possible p) (valid : Achievable p g) : Test p g := by
  obtain ⟨f,k,h,same⟩ := valid
  have hp := permitted ok
  have known : ∀ i ∈ long, g (clean p i) = k (clean p i) :=
    fun i hi => (same i hi).symm.trans (canonical _ hp _ _ h _ hi)
  obtain ⟨a,n,u,r,b,_⟩ := facts _ (survivor ok)
  have sharedLetter (i : Nat) (hi : i ∈ long) (c l : Char)
      (hc : clean p i = c) (hm : (c,l) ∈ fixed) : g c = l := by
    have eq := known i hi
    rw [hc] at eq
    exact eq.trans (stable h.1 hp h.2 _ hm).1
  have only : ∀ i ∈ long, g (clean p i) = 'E' ↔ i = 17+p.2 := by
    intro i hi
    rw [← same i hi,onlyE p hp _ _ h i hi]
  obtain ⟨d,choice⟩ := missingSigns _ hp _ _ h
  refine ⟨?_, sharedLetter 22 (by decide) _ _ a (by decide), sharedLetter 23 (by decide) _ _ n (by decide),
    sharedLetter 21 (by decide) _ _ u (by decide), sharedLetter 42 (by decide) _ _ r (by decide),
    fun ne => sharedLetter 40 (by decide) _ _ (b ne) (by decide),only,?_,?_,?_,?_⟩
  · intro s hs
    rw [spell] at hs
    exact (same _ (inBounds hp _ hs)).symm.trans (longLetters h.1 _ hs)
  · intro l
    by_cases isE : l = 'E'
    · rw [isE,singleE hp only]
      exact ⟨['0'],by decide,1,[],[],rfl⟩
    rw [readBoth hp h same isE]
    obtain ⟨c,nd,_,right⟩ := h.1.2 l
    exact ⟨c,nd,right⟩
  · rw [readBoth hp h same (by decide : 'D' ≠ 'E')]
    exact distinctProjection d
  · rw [readBoth hp h same (by decide : 'L' ≠ 'E')]
    exact missingL hp h
  · rw [readBoth hp h same (by decide : 'F' ≠ 'E'),readBoth hp h same (by decide : 'M' ≠ 'E')]
    exact choice.imp distinctProjection distinctProjection

end Zodiac.Completion
