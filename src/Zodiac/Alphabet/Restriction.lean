import Zodiac.Alphabet.Statements
import Zodiac.Rotation.Extension

namespace Zodiac.Alphabet

open Rotation

variable {α : Type} [DecidableEq α] {k : Key α}

def edges : Word → List (Char × Char)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a,b) :: edges (b :: rest)

theorem follows {next : Char → Char} {xs : Word} (h : Walk next xs)
    (e : Char × Char) (mem : e ∈ edges xs) : next e.1 = e.2 := by
  induction xs with
  | nil => simp [edges] at mem
  | cons a xs ih =>
    cases xs with
    | nil => simp [edges] at mem
    | cons b ys =>
      rcases List.mem_cons.mp mem with rfl | mem
      · exact h.1
      · exact ih h.2 mem

def ValidEdges (s : Word) : Prop :=
  let links := edges (retain s z13) ++ edges (retain s z32)
  ∀ e ∈ links, ∀ d ∈ links, e.1 = d.1 → e.2 = d.2

instance (s : Word) : Decidable (ValidEdges s) := by unfold ValidEdges; infer_instance

def NoDouble (s : Word) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
    ¬ List.IsInfix [a,a] (retain [a,b] z13) ∧ ¬ List.IsInfix [a,a] (retain [a,b] z32)

instance (s : Word) : Decidable (NoDouble s) := by unfold NoDouble; infer_instance

theorem valid_edges (valid : Cycling k) (a : α) (s : Word) (same : ∀ c ∈ s, k c = a) :
    ValidEdges s := by
  obtain ⟨f, l, r⟩ := common_walk (reduce valid a s same)
  have value (p : Char × Char) (mem : p ∈ edges (retain s z13) ++ edges (retain s z32)) :
      f p.1 = p.2 := (List.mem_append.mp mem).elim (follows l p) (follows r p)
  intro e he d hd eq
  exact (value e he).symm.trans ((congrArg f eq).trans (value d hd))

theorem no_double (valid : Cycling k) (a : α) (s : Word) (same : ∀ c ∈ s, k c = a)
    (seen : s ⊆ z13 ++ z32) : NoDouble s := by
  intro u hu v hv ne
  have bad := exclude_other valid ((same v hv).trans (same u hu).symm) (seen hv)
  exact ⟨fun l => ne (bad (.inl l)).symm, fun r => ne (bad (.inr r)).symm⟩

theorem conditions (valid : Cycling k) (c : Char) (seen : c ∈ z32) :
    let s := c :: group k (k c)
    NoDouble s ∧ ValidEdges s := by
  let s := c :: group k (k c)
  have same : ∀ d ∈ s, k d = k c := by
    intro d mem
    rcases List.mem_cons.mp mem with rfl | h
    · rfl
    · exact (mem_group.mp h).2
  have present : s ⊆ z13 ++ z32 := by
    intro d mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact List.mem_append_right _ seen
    · exact List.mem_append_left _ (mem_group.mp h).1
  exact ⟨no_double valid _ s same present, valid_edges valid _ s same⟩

def ordinary : List Word := [[], ['[']]
def useful : List Word := [['E'], ['z'], ['K'], ['K','[']]
def late := ordinary ++ useful

set_option synthInstance.maxSize 1024 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
theorem restriction_table : ∀ s ∈ subsets old,
    (NoDouble ('C' :: s) → s ∈ ordinary) ∧
    (NoDouble ('O' :: s) → s ∈ ordinary) ∧
    (NoDouble ('W' :: s) → ValidEdges ('W' :: s) → s ∈ late ∨ s = ['E','z']) ∧
    (NoDouble ('L' :: s) → ValidEdges ('L' :: s) →
      s ∈ late ∨ ('z' ∈ s ∧ s ≠ ['E','z'])) := by
  decide +kernel

theorem ordinaryCO (valid : Cycling k) :
    group k (k 'C') ∈ ordinary ∧ group k (k 'O') ∈ ordinary := by
  exact ⟨(restriction_table _ (group_subset _)).1 (conditions valid 'C' (by decide +kernel)).1,
         (restriction_table _ (group_subset _)).2.1 (conditions valid 'O' (by decide +kernel)).1⟩

theorem late_choice (valid : Cycling k) :
    ∃ c ∈ ['L','W'], group k (k c) ∈ late := by
  obtain ⟨ww, ew⟩ := conditions valid 'W' (by decide +kernel)
  obtain ⟨wl, el⟩ := conditions valid 'L' (by decide +kernel)
  rcases (restriction_table _ (group_subset _)).2.2.1 ww ew with hw | hw
  · exact ⟨'W', by simp, hw⟩
  rcases (restriction_table _ (group_subset _)).2.2.2 wl el with hl | ⟨hz,hn⟩
  · exact ⟨'L', by simp, hl⟩
  have hwz : 'z' ∈ group k (k 'W') := by rw [hw]; simp
  have eq := (mem_group.mp hz).2.symm.trans (mem_group.mp hwz).2
  exact False.elim (hn (eq ▸ hw))

end Zodiac.Alphabet
