import Zodiac.Retention.Period

namespace Zodiac.Retention

open Rotation Runs Window Overlap

set_option maxRecDepth 32768
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 2048

variable {α : Type} [DecidableEq α] {f : Key α} {k : Key Char} {p : SizeProfile}
variable {x y z t w : Word} {a b c : Char} {i j n : Nat} {pad extend : Bool}

omit [DecidableEq α] in
theorem asLinks (r : run f 0 25 (width extend)) : links f := by
  have lo : 4 < width extend := by cases extend <;> decide
  exact ⟨r.2.2 0 (by omega),r.2.2 2 (by omega),r.2.2 4 lo⟩

theorem need (h : fitsOn x k p) : joint x z32 k := by
  intro d
  obtain ⟨w,nd,_,u,v⟩ := h d
  exact ⟨w,nd,u,v⟩

theorem remaining (hx : sampled x) (hf : limited x) (gt : 1 < x.count a) : a = 'M' := by
  have hr : a ∈ ['A','N','0','M'] :=
    (by decide : ∀ d ∈ z13, 1 < z13.count d → d ∈ ['A','N','0','M']) _
      (List.count_pos_iff.mp (Nat.lt_trans (by decide : 0 < 1) (Nat.lt_of_lt_of_le gt (hx a))))
      (Nat.lt_of_lt_of_le gt (hx a))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  exact hr.resolve_left (by rintro rfl; exact Nat.not_lt_of_le hf.1 gt)
    |>.resolve_left (by rintro rfl; exact Nat.not_lt_of_le hf.2.1 gt)
    |>.resolve_left (by rintro rfl; exact Nat.not_lt_of_le hf.2.2 gt)

theorem rule : Rule := by
  intro g d b s hl u v t ht
  constructor
  · intro h
    refine ⟨required ht (by unfold occurs; decide : occurs z32) (asLinks hl) (need h.1),fun gt => ?_⟩
    have m : 'M' ∈ t := List.count_pos_iff.mp (by omega)
    exact ⟨(period g _ s u t (sub ht)).mp h.1 _ m gt, (period g _ s v t (sub ht)).mp h.2 _ m gt⟩
  rintro ⟨l,r⟩
  constructor
  · apply (period g _ s u t (sub ht)).mpr
    intro c _ gt
    obtain rfl := remaining ht l gt
    exact (r gt).1
  apply (period g _ s v t (sub ht)).mpr
  intro c _ gt
  obtain rfl := remaining ht l gt
  exact (r gt).2

theorem marker {form : Option Char} (h : conjunctionShape form pad k) : k 'M' = 'N' ∨ k 'M' = 'R' := by
  cases form with
  | none => exact Or.inl (congrArg (fun t : Word => t.getD 1 ' ') h.2.2)
  | some d => exact Or.inr (congrArg (fun t : Word => t.getD 3 ' ') h.2.2)

theorem once (h : ∀ c, x.count c ≤ 1) : x.Nodup := by
  induction x with
  | nil => exact .nil
  | cons c t ih =>
    have low := h c
    rw [List.count_cons_self] at low
    exact List.nodup_cons.mpr ⟨List.count_eq_zero.mp (by omega),ih
      (fun b => Nat.le_trans (by rw [List.count_cons]; omega) (h b))⟩

theorem atMost (h : x.Nodup) (c : Char) : x.count c ≤ 1 := by
  rw [h.count]
  split <;> decide

theorem andReadings : AndReadings := by
  intro g d b form letter s hl u v t ht
  have ne : small b (g 'M') ≠ 1 := by
    rcases marker letter with h|h <;> rw [h] <;> cases b <;> decide
  have q := rule g d b s hl u v t ht
  have nd : both t g b → t.Nodup := by
    intro h
    apply once
    intro c
    apply Nat.le_of_not_gt
    intro gt
    obtain ⟨l,r⟩ := q.mp h
    obtain rfl := remaining ht l gt
    exact ne (r gt).1
  refine ⟨⟨nd,fun f => q.mpr ⟨⟨atMost f _,atMost f _,atMost f _⟩,fun g => ?_⟩⟩,fun h => ?_⟩
  · exact (Nat.not_lt_of_le (atMost f _) g).elim
  have eq : z13.eraseDups.length = 8 := by decide
  rw [←eq]
  exact (nd h).length_le_of_subset (fun _ m => List.mem_eraseDups.mpr (sub ht m))

end Zodiac.Retention
