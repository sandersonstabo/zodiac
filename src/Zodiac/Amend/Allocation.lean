import Zodiac.Amend.Budget

namespace Zodiac.Amend

open Rotation Runs Counting Window Inverse Terms Projection
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 58000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

namespace Form

variable {u : Form} {q d : Char} {i₁ i₂ : Nat} {hasH : Bool}

theorem skips (z : reserve k d) (h : a ∈ lone pad ∨ a ∈ long) :
    a ≠ d ∧ a ≠ 'E' := by
  obtain ⟨_,l,g,_⟩ := (poolFacts pad).2 _ z.1
  have e : 'E' ∉ lone pad ∧ 'E' ∉ long := by cases pad <;> decide +kernel
  exact ⟨by rintro rfl; exact h.elim l g,by rintro rfl;exact h.elim e.1 e.2⟩

theorem hiddenCost (z : reserve k d) (h : a ∈ lone pad ∨ a ∈ long)
    (no : a ∉ root k) (u : Form) (extend : Bool) :
    (u.prior k extend d).count a = hidden k a := by
  obtain ⟨ad,ae⟩ := skips z h
  rw [prior,List.count_append,afterRoot k no]
  cases extend <;> cases eq : u.far <;> simp [outside,eq,Ne.symm ad,Ne.symm ae]

theorem ordinary (b : base pad extend k) (nd : openD extend k) (z : reserve k d)
    (s : u.hasShape (k 'A') i₂) (h : u.anchor k q i₁ i₂ hasH) (a : Char) :
    (u.prior k extend d).count a ≤ u.space (k 'A') i₂ hasH a := by
  unfold space
  by_cases ex : a = u.nine ∧ u.nine ≠ k 'A'
  · obtain ⟨rfl,ne⟩ := ex
    obtain ⟨no,size⟩ := h.2.2.1 ne
    rw [hiddenCost z (pad := pad) (.inr s.1) no,size,ite_eq_left (And.intro rfl ne)]
    omega
  rw [ite_eq_right ex]
  by_cases miss : a = 'H' ∧ (!hasH) = true
  · rw [ite_eq_left miss]
    obtain ⟨rfl,no⟩ := miss
    have away := h.2.2.2.1 (by simpa using no)
    have never := (poolFacts pad).2 _ z.1 |>.2.2.2
    rw [prior,List.count_append,afterRoot _ (absent away).1,(absent away).2]
    cases extend <;> cases t : u.far <;> simp [outside,t,never]
  rw [ite_eq_right miss,prior,List.count_append]
  by_cases last : u.far = true ∧ a = 'I'
  · obtain ⟨far,rfl⟩ := last
    rw [ite_eq_left (And.intro far rfl)]
    have e := h.2.2.2.2 far
    have skip (c : Char) (m : c ∈ signs) (n : c ≠ 'E') : k c ≠ 'I' := by
      rw [← e]
      exact fun eq => n (simpleOf b.1.2.1 c ((signsSeen _).mp m) 'E' (by decide +kernel) eq)
    have no : 'I' ∉ (signs.map k).take (leadingCount extend) := by
      have sub : (signs.map k).take (leadingCount extend) ⊆ "AN0K".toList.map k := by
        change (signs.map k).take (leadingCount extend) ⊆ (signs.map k).take 4
        apply List.take_subset_take_left
        cases extend <;> decide +kernel
      intro m
      obtain ⟨c,hc,eq⟩ := List.mem_map.mp (sub m)
      have small : ∀ c ∈ "AN0K".toList, c ∈ signs ∧ c ≠ 'E' := by decide +kernel
      exact skip c (small c hc).1 (small c hc).2 eq
    rw [allocated,List.count_append,List.count_eq_zero_of_not_mem no]
    have count := List.nodup_iff_count.mp b.1.2.1 'I'
    cases extend <;> simp [outside,far,count]
  rw [ite_eq_right last]
  by_cases eq : a = d
  · subst a
    rw [afterRoot _ (absent z.2).1,(absent z.2).2]
    have enough : 1 ≤ budgetFor d := by unfold budgetFor;split <;> decide
    have cap : (u.outside extend d).count d ≤ 1 := by
      apply List.nodup_iff_count.mp
      cases extend <;> cases t : u.far <;> simp [outside,t]
    omega
  apply Nat.add_le_add (usage b nd a)
  cases extend <;> cases t : u.far <;> simp [outside,t,Ne.symm eq]
  by_cases same : a = 'E' <;> simp [same,Ne.symm]

theorem validFamily (h : u.ready pad extend k q i₁ i₂ hasH) (z : reserve k d) (c : Char) :
    (u.family k extend q d).count c ≤ sharedSize pad c := by
  obtain ⟨b,nd,shape,limit,h,_,_,_,first,same,both,ok⟩ := h
  change (u.prior k extend d ++ u.common ++ [q]).count c ≤ _
  rw [List.count_append,List.count_append]
  by_cases eq : c = q
  · subst c
    rw [hiddenCost z ok h.1,h.2.1,both,List.count_singleton_self,sharedSize,same]
    omega
  rw [List.count_eq_zero_of_not_mem (by simp [eq] : c ∉ [q]),Nat.add_zero]
  by_cases mem : c ∈ u.common
  · exact Nat.le_trans (Nat.add_le_add_right (ordinary b nd z shape h c) _)
      (Nat.le_trans (limit c mem eq) (raiseSize pad c))
  rw [List.count_eq_zero_of_not_mem mem,Nat.add_zero]
  exact external b z c

theorem labels (h : u.ready pad extend k q i₁ i₂ hasH) (z : reserve k d) :
    u.family k extend q d ⊆ Partial.alphabet := by
  have b := h.1
  have sub := List.Subset.trans b.1.2.2.1 (roomCommon pad).2.2.2.1
  have spare := (roomCommon pad).2.2.2.1 ((poolFacts pad).1 z.1)
  have chosen : q ∈ Partial.alphabet := h.2.2.2.2.2.1
  have late : 'E' ∈ Partial.alphabet := by decide +kernel
  have w : u.outside extend d ⊆ Partial.alphabet := by
    cases extend <;> cases e : u.far <;> simp [outside,e,spare,late]
  have before : u.common ⊆ Partial.alphabet := List.Subset.trans h.2.2.1.2.2.1
    (by decide +kernel)
  intro c hc
  simp only [family,List.mem_append,List.mem_singleton] at hc
  rcases hc with (((m|m)|m)|m)|rfl
  · exact sub m
  · exact sub (List.take_subset _ _ m)
  · exact w m
  · exact before m
  exact chosen

end Form

end Zodiac.Amend
