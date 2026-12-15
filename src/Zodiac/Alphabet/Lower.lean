import Zodiac.Alphabet.Restriction

namespace Zodiac.Alphabet

open Rotation

variable {α : Type} [DecidableEq α] {k other : Key α} {a : α} {extra : List α}

def Obstruction (s : Word) : Prop :=
  s.Nodup ∧ (∀ a ∈ s, a ∈ z13 ++ z32) ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬NoDouble [a,b]

instance (s : Word) : Decidable (Obstruction s) := by unfold Obstruction; infer_instance

theorem different (valid : Cycling k) (s : Word) (h : Obstruction s) : (s.map k).Nodup := by
  induction s with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨unique, seen, clash⟩ := h
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp unique
    apply List.nodup_cons.mpr
    constructor
    · intro mem
      obtain ⟨b, hb, eq⟩ := List.mem_map.mp mem
      have ne : a ≠ b := fun e => absent (e ▸ hb)
      apply clash a (by simp) b (by simp [hb]) ne
      apply no_double valid (k a) [a,b] (by simp [eq])
      intro c hc
      exact seen c (by simp at hc; rcases hc with rfl | rfl <;> simp [hb])
    · exact ih ⟨tail, fun c hc => seen c (by simp [hc]),
        fun c hc d hd => clash c (by simp [hc]) d (by simp [hd])⟩

theorem sixNeeded : SixNeeded := by
  intro α _ key h
  exact different h _ (by decide +kernel)

theorem late_distinct (valid : Cycling k) {c : Char} (mem : c ∈ ['L','W']) :
    [k 'C', k 'O', k c].Nodup := by
  have test : ∀ d ∈ ['L','W'], Obstruction ['C','O',d] := by decide +kernel
  exact different valid _ (test c mem)

theorem conserved (same : ∀ c ∈ z13, other c = k c) (a : α) :
    group other a = group k a := by
  unfold group project
  apply List.filter_congr
  intro c h
  rw [same c (List.mem_eraseDups.mp h)]

theorem no_old (h : group k a = []) : a ∉ z13.map k := by
  intro mem
  obtain ⟨c, hc, eq⟩ := List.mem_map.mp mem
  have inside := mem_group.mpr ⟨hc, eq⟩
  rw [h] at inside
  exact List.not_mem_nil inside

theorem use_hook (h : group k a = ['[']) : hookAlone k = true ∧ a = k '[' := by
  have atHook : '[' ∈ group k a := by rw [h]; simp
  have eq := (mem_group.mp atHook).2
  have same : classOf k '[' = ['['] := by
    change group k (k '[') = _
    rw [eq, h]
  exact ⟨by simp [hookAlone, same], eq.symm⟩

theorem use_other (h : group k a ∈ useful) : spareClass k = true := by
  simp only [useful, List.mem_cons, List.not_mem_nil, or_false] at h
  have record (c : Char) (mem : c ∈ group k a) : classOf k c = group k a := by
    change group k (k c) = _
    rw [(mem_group.mp mem).2]
  rcases h with e | e | e | e
  · have r := record 'E' (by rw [e]; simp)
    simp [spareClass, r, e]
  · have r := record 'z' (by rw [e]; simp)
    simp [spareClass, r, e]
  · have r := record 'K' (by rw [e]; simp)
    simp [spareClass, r, e]
  · have r := record 'K' (by rw [e]; simp)
    simp [spareClass, r, e]

omit [DecidableEq α] in
def allow (b : Bool) (a : α) := if b then [a] else []

omit [DecidableEq α] in
theorem allow_length (b : Bool) (a : α) : (allow b a).length = b.toNat := by
  cases b <;> rfl

theorem ordinary_bound (sol : Completion k other extra) {c : Char} (seen : c ∈ z32)
    (shape : group other (other c) ∈ ordinary) :
    other c ∈ extra ++ allow (hookAlone k) (k '[') := by
  rw [conserved sol.1] at shape
  simp only [ordinary, List.mem_cons, List.not_mem_nil, or_false] at shape
  rcases shape with empty | hook
  · exact List.mem_append_left _ ((sol.2.2 c seen).resolve_left (no_old empty))
  · obtain ⟨yes, eq⟩ := use_hook hook
    exact List.mem_append_right _ (by simp [allow, yes, eq])

theorem lower (sol : Completion k other extra) : required k ≤ extra.length := by
  obtain ⟨c, mem, hc⟩ := late_choice sol.2.1
  obtain ⟨hC, hO⟩ := ordinaryCO sol.2.1
  have seen : c ∈ z32 := (by decide +kernel : ∀ b ∈ ['L','W'], b ∈ z32) c mem
  let pool := extra ++ allow (hookAlone k) (k '[') ++ allow (spareClass k) (other c)
  have a : other 'C' ∈ pool :=
    List.mem_append_left _ (ordinary_bound sol (by decide +kernel) hC)
  have b : other 'O' ∈ pool :=
    List.mem_append_left _ (ordinary_bound sol (by decide +kernel) hO)
  have d : other c ∈ pool := by
    rcases List.mem_append.mp hc with simple | special
    · exact List.mem_append_left _ (ordinary_bound sol seen simple)
    · rw [conserved sol.1] at special
      exact List.mem_append_right _ (by simp [allow, use_other special])
  have contained : [other 'C', other 'O', other c] ⊆ pool := by
    intro item hi
    simp at hi
    rcases hi with rfl | rfl | rfl <;> assumption
  have minimum := (late_distinct sol.2.1 mem).length_le_of_subset contained
  simp only [pool, List.length_cons, List.length_nil, List.length_append, allow_length] at minimum
  unfold required
  omega

end Zodiac.Alphabet
