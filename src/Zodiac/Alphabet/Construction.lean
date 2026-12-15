import Zodiac.Alphabet.Lower

namespace Zodiac.Alphabet

open Rotation

variable {α : Type} [DecidableEq α] {k : Key α} {a : α}

def lane (paired : Bool) (c : Char) : Fin 3 :=
  if c = 'O' then 1 else
  if c = 'C' ∨ c = '9' ∨ (paired ∧ c ∉ ['L','P','W']) then 0 else 2

def material (s : Word) (paired : Bool) (i : Fin 3) :=
  z32.filter fun c => if c ∈ z13 then s.contains c else decide (lane paired c = i)

def trial (s : Word) (paired : Bool) (i : Fin 3) : Prop :=
  let ys := material s paired i
  let cycle := (if 'K' ∈ s then ['K'] else []) ++ ys.eraseDups
  cycle.Nodup ∧ List.IsInfix (retain s z13) (copies cycle 2) ∧ List.IsInfix ys (copies cycle 2)

instance (s : Word) (paired : Bool) (i : Fin 3) : Decidable (trial s paired i) := by
  unfold trial
  infer_instance

def permitted (paired : Bool) (i : Fin 3) : List Word :=
  match i with
  | 0 => if paired then [[]] else ordinary
  | 1 => [[]]
  | 2 => if paired then [['K','[']] else [[], ['E'], ['z'], ['K']]

set_option synthInstance.maxSize 1024 in
theorem templates : ∀ (paired : Bool) (i : Fin 3), ∀ s ∈ permitted paired i, trial s paired i := by
  decide +kernel

def paint (key : Key α) (f : Fin 3 → α) (paired : Bool) : Key α := fun c =>
  if c ∈ z13 then key c else f (lane paired c)

omit [DecidableEq α] in
theorem preserves (key : Key α) (f : Fin 3 → α) (paired : Bool) :
    ∀ c ∈ z13, paint key f paired c = key c := by
  intro c hc
  simp [paint, hc]

theorem paints (s : Solo k) (t : ObeysTriples k) {f : Fin 3 → α} {paired : Bool}
    (inj : Function.Injective f) (shape : ∀ i, group k (f i) ∈ permitted paired i) :
    Cycling (paint k f paired) := by
  intro b
  rw [agreement (preserves _ _ _)]
  by_cases used : ∃ i, f i = b
  · obtain ⟨i,rfl⟩ := used
    have proj : project (paint k f paired) (f i) z32 = material (group k (f i)) paired i := by
      apply List.filter_congr
      intro c _
      by_cases h : c ∈ z13
      · simp [paint, h, mem_group]
      · simp [paint, h, inj.eq_iff]
    obtain ⟨unique, left, right⟩ := templates paired i _ (shape i)
    rw [proj, ← retain_short]
    exact ⟨_, unique, ⟨2, left⟩, ⟨2, right⟩⟩
  · have proj : project (paint k f paired) b z32 = retain (group k b) z32 := by
      apply List.filter_congr
      intro c _
      have different : f (lane paired c) ≠ b := fun h => used ⟨_, h⟩
      by_cases h : c ∈ z13 <;> simp [paint, h, different, mem_group]
    rw [proj]
    exact common_old s t b

def palette (p q r : α) (i : Fin 3) : α :=
  match i with
  | 0 => p
  | 1 => q
  | 2 => r

omit [DecidableEq α] in
theorem distinct_palette {p q r : α} (unique : [p,q,r].Nodup) :
    Function.Injective (palette p q r) := by
  simp at unique
  intro x y
  match x, y with
  | 0, 0 | 1, 1 | 2, 2 => exact fun _ => rfl
  | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => simp [palette]; grind

theorem give {p q r : α} (s : Solo k) (t : ObeysTriples k) {paired : Bool} {extra : List α}
    (unique : [p,q,r].Nodup)
    (ps : group k p ∈ permitted paired 0) (qs : group k q = [])
    (rs : group k r ∈ permitted paired 2)
    (seen : [p,q,r] ⊆ z13.map k ++ extra) :
    Completion k (paint k (palette p q r) paired) extra := by
  refine ⟨preserves _ _ _, paints s t (distinct_palette unique) ?_, ?_⟩
  · intro i
    match i with
    | 0 => exact ps
    | 1 => exact List.mem_cons.mpr (.inl qs)
    | 2 => exact rs
  · intro c _
    by_cases h : c ∈ z13
    · exact .inl (by rw [preserves _ _ _ _ h]; exact List.mem_map_of_mem h)
    · simp only [paint, ite_eq_right h]
      apply List.mem_append.mp
      apply seen
      match lane paired c with
      | 0 | 1 | 2 => simp [palette]

theorem blank (h : Fresh k a) : group k a = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c mem
  exact fresh_iff.mp h c (mem_group.mp mem).1 (mem_group.mp mem).2

omit [DecidableEq α] in
theorem safe {c : Char} (seen : c ∈ z13) (fresh : Fresh k a) : k c ≠ a :=
  fresh_iff.mp fresh c seen

theorem split_hook (h : hookAlone k = true) :
    group k (k '[') = ['['] ∧ ∀ c ∈ ['E','z','K'], k '[' ≠ k c := by
  have one : group k (k '[') = ['['] := by simpa [hookAlone, classOf, group, old] using h
  refine ⟨one, ?_⟩
  intro c hc eq
  have marks : ∀ d ∈ ['E','z','K'], d ∈ z13 ∧ d ≠ '[' := by decide +kernel
  have mem : c ∈ group k (k '[') := mem_group.mpr ⟨(marks _ hc).1, eq.symm⟩
  rw [one] at mem
  exact (marks _ hc).2 (List.mem_singleton.mp mem)

theorem reusable (h : spareClass k = true) :
    ∃ c ∈ ['E','z','K'], group k (k c) = [c] ∨ (c = 'K' ∧ group k (k c) = ['K','[']) := by
  simp only [spareClass, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((e | e) | e) | e
  · exact ⟨'E', by simp, .inl e⟩
  · exact ⟨'z', by simp, .inl e⟩
  · exact ⟨'K', by simp, .inl e⟩
  · exact ⟨'K', by simp, .inr ⟨rfl,e⟩⟩

end Zodiac.Alphabet
