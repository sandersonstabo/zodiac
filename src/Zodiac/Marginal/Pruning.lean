import Zodiac.Marginal.Leaders

namespace Zodiac.Marginal.Leaders

open Rotation Tensor Counting

theorem feasibility : Feasibility := by
  intro s e h
  rw [entry,feasible]
  have outside (xs : Word) (x : Char) : x ∈ available xs ↔ x ∈ Partial.alphabet ∧ x ∉ xs := by
    simp [available]
  simp only [selection,letters,outside,row,linked,fixed,subsetExpand,List.length_cons,List.length_nil,
    List.mem_cons,List.not_mem_nil,List.nil_subset,List.nodup_cons,List.nodup_nil,collide,
    Bool.or_eq_false_iff,beq_eq_false_iff_ne]
  grind

theorem frameCount : FrameCount := by
  have az : Partial.alphabet.Nodup := by decide +kernel
  refine ⟨selectionCount "ANz0MK".toList Partial.alphabet (by decide +kernel) az,?_,?_⟩
  · intro s h
    refine ⟨?_,az.filter (fun c => !(fixed s).contains c)⟩
    rw [letters,available,Board.removeSize az h.2.1 h.1,h.2.2]
    rfl
  · intro v
    exact ⟨⟨v.right.b,v.right.a,v.left.a,v.left.b,v.right.c,v.left.c⟩,v.e,v.hook,rfl⟩

theorem separation : Separation := by
  intro p k hk cue s e h
  rw [weight,factorization p k hk,left,right]
  have same : prefixMass p k cue (linked s e h) s.o s.n =
      prefixMass p k cue (linked s e ' ') s.o s.n := rfl
  rw [same]
  simp only [linked]
  ac_rfl

theorem subtract (xs : Word) (f : Char → Nat) (i : Char) (hi : i ∈ xs) :
    sumBy xs f = f i + sumBy (xs.erase i) f := by
  induction xs with
  | nil => simp at hi
  | cons a xs ih =>
    by_cases eq : a = i
    · subst a
      simp [sumBy]
    · rw [List.erase_cons_tail (by simp [eq])]
      have rest := ih ((List.mem_cons.mp hi).resolve_left (Ne.symm eq))
      simp only [sumBy,List.map_cons,List.sum_cons] at *
      omega

theorem rowTotal : RowTotal := by
  intro p k hk cue s e he
  rw [subtract (letters s) (right p k s) e he,Nat.add_sub_cancel_left,distribute]
  exact congruence _ _ _ (fun h => separation p k hk cue s e h)

theorem pruning : Pruning := by
  intro p k hk cue s u v bound hu hv e h good threshold
  obtain ⟨_,he,hh,_⟩ := (feasibility s e h).mp good
  rw [separation p k hk] at threshold
  exact ⟨Nat.le_trans threshold (Nat.mul_le_mul (hu e he) (hv h hh)),
    Nat.le_trans threshold (Nat.mul_le_mul_left _ (hv h hh))⟩

end Zodiac.Marginal.Leaders
