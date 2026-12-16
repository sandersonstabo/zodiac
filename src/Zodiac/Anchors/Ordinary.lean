import Zodiac.Anchors.Table

namespace Zodiac.Anchors

open Rotation Clues Spelling Counting
open Covering (Spot spots)

theorem possible (p : Spot) :
    (∃ x y, ordinary x y p) ↔ p ∈ viableSpots := by
  simp only [viableSpots,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨x,y,h,k,left,right⟩
    exact ⟨h,consistent (k := k) fun q hq =>
      (List.mem_append.mp hq).elim
        (fun hp => left q (List.mem_append_left _ hp)) (right q)⟩
  rintro ⟨h,ok⟩
  obtain ⟨k,hk⟩ := realizes ok
  refine ⟨k 'E',k '[',h,k,?_,fun q hq => hk q (List.mem_append_right _ hq)⟩
  intro q hq
  rcases List.mem_append.mp hq with r | r
  · exact hk q (List.mem_append_left _ r)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at r
  rcases r with rfl | rfl <;> rfl

theorem fits (p : Spot) (x y : Char) :
    ordinary x y p ↔ p ∈ viableSpots ∧ use x y (blanks p) = true := by
  constructor
  · intro h
    refine ⟨(possible _).mp ⟨x,y,h⟩,List.all_eq_true.mpr ?_⟩
    obtain ⟨_,k,left,right⟩ := h
    have hx : k 'E' = x := left ('E',x) (by simp [span])
    have hy : k '[' = y := left ('[',y) (by simp [span])
    intro q hq
    have parts := List.mem_filter.mp hq
    have eq := right q parts.1
    simp only [Bool.or_eq_true,beq_iff_eq] at parts
    rcases parts.2 with isE | isH
    · simpa [isE,hx] using congrArg (fun c => decide (q.2 = c)) eq.symm
    · simp [isH,← eq,hy]
  rintro ⟨hp,yes⟩
  obtain ⟨u,v,h,k,left,right⟩ := (possible _).mpr hp
  let j : Key Char := fun i => if i = 'E' then x else if i = '[' then y else k i
  refine ⟨h,j,?_,?_⟩
  · intro q hq
    rcases List.mem_append.mp hq with r | r
    · have off : ∀ q ∈ outline, q.1 ≠ 'E' ∧ q.1 ≠ '[' := by decide +kernel
      obtain ⟨a,b⟩ := off _ r
      simpa [j,a,b] using left q (List.mem_append_left _ r)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at r
    rcases r with rfl | rfl <;> rfl
  intro q hq
  by_cases same : q.1 = 'E' ∨ q.1 = '['
  · have mem : q ∈ blanks p := List.mem_filter.mpr ⟨hq,by simpa using same⟩
    have out := beq_iff_eq.mp (List.all_eq_true.mp yes q mem)
    rcases same with a | a <;> simpa [j,a] using out.symm
  have a : q.1 ≠ 'E' := fun r => same (.inl r)
  have b : q.1 ≠ '[' := fun r => same (.inr r)
  simpa [j,a,b] using right q hq

theorem frequency (x y : Char) : groups.countP (use x y) = number x y := by
  simp only [groups,List.countP_append,List.countP_replicate,List.countP_cons,
    List.countP_nil,eTag,hTag,List.cons_append,List.nil_append]
  simp [use,number]
  grind

theorem separate : viableSpots.Nodup := List.filter_sublist.nodup Covering.complete.2.1

theorem every (x y : Char) : Size (ordinary x y) (number x y) := by
  refine ⟨viableSpots.filter (use x y ∘ blanks),List.filter_sublist.nodup separate,?_,?_⟩
  · have same := (grouped.filter (use x y)).length_eq
    rw [List.filter_map,List.length_map] at same
    rw [same,←List.countP_eq_length_filter,frequency]
  intro p
  rw [fits,List.mem_filter]
  rfl

theorem baseline (p : Spot) :
    (∀ x y, ordinary x y p) ↔ p ∈ viableSpots ∧ blanks p = [] := by
  constructor
  · intro h
    refine ⟨((fits _ _ _).mp (h 'A' 'A')).1,?_⟩
    have first := ((fits _ _ _).mp (h 'A' 'A')).2
    have other := ((fits _ _ _).mp (h 'B' 'B')).2
    cases e : blanks p with
    | nil => rfl
    | cons q qs =>
      simp [use,e] at first other
      exact (by decide +kernel : 'A' ≠ 'B') (first.1.symm.trans other.1) |>.elim
  rintro ⟨h,u⟩ x y
  apply (fits _ _ _).mpr
  exact ⟨h,by simp [u,use]⟩

theorem counts : Ordinary := by
  refine ⟨every,every 'I' 'R',⟨viableSpots,separate,?_,fun p => (possible p).symm⟩,?_⟩
  · have q := grouped.length_eq
    rw [List.length_map] at q
    exact q.trans (by decide +kernel)
  refine ⟨viableSpots.filter ((fun m : Mask => m.isEmpty) ∘ blanks),
    List.filter_sublist.nodup separate,?_,?_⟩
  · have q := (grouped.filter fun m => m.isEmpty).length_eq
    rw [List.filter_map,List.length_map] at q
    exact q.trans (by decide +kernel)
  intro p
  simp [baseline]

end Zodiac.Anchors
