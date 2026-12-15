import Zodiac.Alternation.Prefix
import Zodiac.Completion.Neighbor

namespace Zodiac.Alternation

open Rotation Completion

variable {w : Word} {a b : Char} {g : Key Char}

theorem followsToAlternates (h : Follows w) : Alternates w := by
  intro a ha b hb ne sub
  have both := filter_common (fun s => [a,b].contains s) (emptyStart h)
  exact ne (doubled both (.inr sub) (.inr (by simp [hb]))).symm

theorem alternatesToSpans (h : Alternates w) : Spans w := by
  intro a gap inside b seen
  by_cases ha : b = a
  · exact List.mem_cons.mpr (.inl ha)
  by_cases present : b ∈ gap
  · exact List.mem_cons.mpr (.inr present)
  have apart : ∀ s ∈ gap, s ≠ b := fun _ hs eq => present (eq ▸ hs)
  have hfilter : (a :: gap ++ [a]).filter (fun c => [a,b].contains c) =
      a :: gap.filter (fun c => [a,b].contains c) ++ [a] := by simp
  have only : ∀ c ∈ gap.filter (fun s => [a,b].contains s), c = a := by
    intro c hc
    obtain ⟨yes,e⟩ := List.mem_filter.mp hc
    simp [apart c yes] at e
    exact e
  have pair : List.IsInfix [a,a] (retain [a,b] w) := by
    have localPair : List.IsInfix [a,a] (a :: gap.filter (fun s => [a,b].contains s) ++ [a]) := by
      cases e : gap.filter (fun s => [a,b].contains s) with
      | nil => exact List.infix_refl _
      | cons c rest =>
        have eq := only c (by rw [e];simp)
        subst c
        exact ⟨[],rest ++ [a],by simp⟩
    rw [← hfilter] at localPair
    exact localPair.trans (inside.filter _)
  exact False.elim (h a (inside.subset (by simp)) b seen (Ne.symm ha) pair)

theorem spansToFollows (h : Spans w) : Follows w := by
  obtain ⟨c,nd,sub,pre⟩ := cover h
  obtain ⟨n,hn⟩ := followsPrefix h nd sub pre
  exact ⟨c,nd,n,hn.isInfix⟩

theorem pairCriterion : PairCriterion :=
  fun _ => ⟨followsToAlternates,fun h => spansToFollows (alternatesToSpans h)⟩

theorem spanCriterion : SpanCriterion :=
  fun _ => ⟨fun h => alternatesToSpans (followsToAlternates h),spansToFollows⟩

theorem preserve {l : Char} (first : g a = l) (second : g b = l) :
    retain [a,b] (project g l w) = retain [a,b] w := by
  unfold retain project
  rw [List.filter_filter]
  apply List.filter_congr
  intro c _
  by_cases ha : c = a
  · simp [ha,first]
  by_cases hb : c = b
  · simp [hb,second]
  simp [ha,hb]

theorem keyCriterion : KeyCriterion := by
  intro w g
  constructor
  · intro all a b bad eq
    have both := filter_common (fun s => [a,b].contains s) (emptyStart (all (g a)))
    change Common [] (retain [a,b] (project g (g a) w)) at both
    rw [preserve rfl eq.symm] at both
    exact bad.1 (doubled both (.inr bad.2.2) (.inr (by simp [retain,bad.2.1]))).symm
  · intro ok l
    apply (pairCriterion _).mpr
    intro a ha b hb ne pair
    obtain ⟨_,ea⟩ := List.mem_filter.mp ha
    obtain ⟨seen,eb⟩ := List.mem_filter.mp hb
    have va := of_decide_eq_true ea
    have vb := of_decide_eq_true eb
    rw [preserve va vb] at pair
    exact ok a b ⟨ne,seen,pair⟩ (va.trans vb.symm)

end Zodiac.Alternation
