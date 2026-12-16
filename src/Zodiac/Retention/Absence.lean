import Zodiac.Retention.Statements

namespace Zodiac.Retention

open Rotation Runs Window Overlap

set_option maxRecDepth 32768
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 2048

variable {α : Type} [DecidableEq α] {f : Key α} {k : Key Char} {p : SizeProfile}
variable {x y z t w : Word} {a b c : Char} {i j n : Nat} {pad extend : Bool}

theorem sub (h : sampled x) : x ⊆ z13 := by
  intro a m
  have c := List.count_pos_iff.mpr m
  exact List.count_pos_iff.mp (Nat.lt_of_lt_of_le c (h a))

theorem twice (h : 1 < x.count a) (same : ∀ b ∈ x, b = a) :
    List.IsInfix [a,a] x := by
  have size := List.count_eq_length.mpr (fun b m => (same b m).symm)
  have e : x = List.replicate (x.count a - 2 + 2) a :=
    List.eq_replicate_iff.mpr ⟨by omega, same⟩
  exact ⟨[], List.replicate (x.count a - 2) a, by simpa [List.replicate_succ] using e.symm⟩

theorem unaccompanied (h : joint x y f) (out : b ∉ x) (seen : b ∈ y)
    (same : f a = f b) : x.count a ≤ 1 := by
  apply Nat.le_of_not_gt
  intro rare
  have e : a ∈ x := List.count_pos_iff.mp (by omega)
  let q := fun c => decide (c = a ∨ c = b)
  have common := filter_common q (h (f a))
  have l : 1 < ((project f (f a) x).filter q).count a := by
    unfold project
    rw [List.count_filter (by simp [q]), List.count_filter (by simp)]
    omega
  have mono : ∀ c ∈ (project f (f a) x).filter q, c = a := by
    simp only [List.mem_filter, project, q, decide_eq_true_eq]
    rintro c ⟨⟨m,_⟩,rfl|rfl⟩
    · rfl
    · exact (out m).elim
  have m : b ∈ (project f (f a) y).filter q := by simp [project,q,seen,same]
  exact out ((doubled common (.inl (twice l mono)) (.inr m)).symm ▸ e)

theorem required (h : sampled x) (present : occurs y) (hl : links f) (hcy : joint x y f) :
    limited x := by
  have s := sub h
  exact ⟨unaccompanied hcy (fun m => (by decide : 'C' ∉ z13) (s m)) present.1 hl.1,
    unaccompanied hcy (fun m => (by decide : 'L' ∉ z13) (s m)) present.2.1 hl.2.1,
    unaccompanied hcy (fun m => (by decide : 'P' ∉ z13) (s m)) present.2.2 hl.2.2⟩

theorem lengthBySign (s : x ⊆ z13) :
    x.length = x.count 'A' + x.count 'E' + x.count 'N' + x.count 'z' + x.count '0' +
      x.count 'K' + x.count 'M' + x.count '[' := by
  induction x with
  | nil => decide
  | cons c t ih =>
    have e := ih (fun _ m => s (List.mem_cons_of_mem _ m))
    have cs : c ∈ ['A','E','N','z','0','K','M','['] :=
      (by decide : ∀ d ∈ z13, d ∈ ['A','E','N','z','0','K','M','[']) c (s List.mem_cons_self)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at cs
    rcases cs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp <;> omega

theorem lengthBound (h : sampled x) (hf : limited x) :
    x.length ≤ 8 + (x.count 'M' - 1) ∧ x.length ≤ 9 ∧ (x.length = 9 → x.count 'M' = 2) := by
  obtain ⟨_,_,_⟩ := hf
  have s := lengthBySign (sub h)
  have h1 : x.count 'E' ≤ 1 := h 'E'
  have h2 : x.count 'z' ≤ 1 := h 'z'
  have h3 : x.count 'K' ≤ 1 := h 'K'
  have h4 : x.count '[' ≤ 1 := h '['
  have h5 : x.count 'M' ≤ 2 := h 'M'
  omega

theorem countLimit : CountLimit := by
  intro _ _ g u v hx hv hl h
  have t := required hx hv hl h
  exact ⟨t, (lengthBound hx t).2⟩

end Zodiac.Retention
