import Zodiac.Regions.Rules
import Zodiac.Catalog.Cover

namespace Zodiac.Regions

open scoped Classical
variable {ι : Type} [DecidableEq ι] {f : Legal ι} {a b x : Group ι}

theorem forced (a x : Group ι) (i : ι) : within (force a i) x ↔ within a x ∧ x i := by
  simp only [within,force,Bool.or_eq_true,beq_iff_eq]
  grind

theorem banned (x b : Group ι) (i : ι) : within x (ban b i) ↔ within x b ∧ ¬x i := by
  simp only [within,ban,Bool.and_eq_true,bne_iff_ne]
  grind

theorem tighter (h : downward f) :
    box a (narrow f a b) x ∧ f x ↔ box a b x ∧ f x := by
  constructor
  · rintro ⟨⟨left,right⟩,ok⟩
    refine ⟨⟨left,?_⟩,ok⟩
    intro i hi
    have both := right i hi
    simp only [narrow,Bool.and_eq_true] at both
    exact both.1
  rintro ⟨⟨left,right⟩,ok⟩
  refine ⟨⟨left,?_⟩,ok⟩
  intro i hi
  have included := h _ _ ((forced a x i).mpr ⟨left,hi⟩) ok
  simp [narrow,right i hi,included]

theorem correct : Correct := by
  intro ι inst f h a b result tree x
  induction tree with
  | @reject a b bad =>
    have no : ¬(box a b x ∧ f x) := fun s => Bool.false_ne_true (bad.symm.trans (h _ _ s.1.1 s.2))
    simp [no]
  | @accept a b yes =>
    by_cases hit : box a b x
    · simp [contains,hit,h _ _ hit.2 yes]
    simp [contains,hit]
  | prune _ ih =>
    rw [ih]
    simp only [tighter h]
  | @split a b i u v _ _ left right =>
    rw [List.filter_append,List.length_append,left,right]
    by_cases atI : x i <;> simp [box,forced,banned,atI] <;> congr 1 <;> exact Subsingleton.elim _ _

theorem conflict : Conflict := by
  intro ι f a b good bad sub
  apply Classical.byContradiction
  intro miss
  have eq : a = b := by
    funext i
    apply Bool.eq_iff_iff.mpr
    exact ⟨sub i,fun h => Classical.byContradiction fun ne => miss ⟨i,h,ne⟩⟩
  exact bad (eq ▸ good)

theorem combination : Combination := by
  intro ι α a b i same x
  constructor
  · intro h
    have common (j : ι) (hj : j ≠ i) : a j (x j) = true ∧ b j (x j) = true := by
      have inside := h j
      simp [merged,same j hj] at inside
      exact ⟨(congrFun (same j hj) _).trans inside,inside⟩
    have both := h i
    simp only [merged,Bool.or_eq_true] at both
    rcases both with left|right
    · left
      intro j
      by_cases eq : j = i
      · rwa [eq]
      exact (common j eq).1
    right
    intro j
    by_cases eq : j = i
    · rwa [eq]
    exact (common j eq).2
  rintro (ha|hb) j
  · simp [merged,ha j]
  simp [merged,hb j]

theorem monotone : Monotone := by
  intro letters a b sub yes
  simp only [allowed,List.any_eq_true,List.all_eq_true,List.mem_filter,List.contains_iff_mem] at yes ⊢
  obtain ⟨c,hc,inside⟩ := yes
  exact ⟨c,hc,fun i hi => inside i ⟨hi.1,sub _ hi.2⟩⟩

theorem withBase : WithBase := by
  intro fixed choices fixedInside choicesInside
  constructor
  · intro a b sub good
    unfold pinned at *
    refine monotone _ _ _ ?_ good
    intro i hi
    simp only [Bool.or_eq_true] at hi ⊢
    exact hi.imp_right (sub i)
  intro g
  have inside : fixed ++ choices.filter g ⊆ Catalog.glyphs := by
    intro i hi
    rcases List.mem_append.mp hi with left|right
    · exact fixedInside left
    exact choicesInside (List.mem_filter.mp right).1
  rw [(Catalog.classification.2.2.2 _ inside).2]
  simp only [pinned,allowed,List.any_eq_true,List.all_eq_true,List.mem_filter,List.mem_append,
    List.contains_iff_mem,Bool.or_eq_true,Catalog.Inside,List.subset_def]
  grind

end Zodiac.Regions
