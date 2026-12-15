import Zodiac.Rotation.Exclusions

namespace Zodiac.Rotation

def old : Word := z13.eraseDups

def subsets : Word → List Word
  | [] => [[]]
  | a :: rest =>
    let tail := subsets rest
    tail ++ tail.map (a :: ·)

def PairRule (s : Word) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ List.IsInfix [a,a] (retain [a,b] z13)

def TripleRule (s : Word) : Prop :=
  'N' ∈ s → '[' ∈ s → 'M' ∉ s ∧ 'z' ∉ s

def Initial (s : Word) : Prop :=
  let c := (retain s z13).eraseDups
  c.Nodup ∧ List.IsInfix (retain s z13) (copies c 3)

def Continuation (s : Word) : Prop :=
  let c := (retain s z13).eraseDups
  List.IsInfix (retain s z32) (copies c 2)

instance (s : Word) : Decidable (PairRule s) := by unfold PairRule; infer_instance
instance (s : Word) : Decidable (TripleRule s) := by unfold TripleRule; infer_instance
instance (s : Word) : Decidable (Initial s) := by unfold Initial; infer_instance
instance (s : Word) : Decidable (Continuation s) := by unfold Continuation; infer_instance

theorem filter_in_subsets (xs : Word) (p : Char → Bool) :
    xs.filter p ∈ subsets xs := by
  induction xs with
  | nil => simp [subsets]
  | cons a xs ih =>
    by_cases ha : p a = true
    · exact List.mem_append_right _ (by simpa [ha] using List.mem_map_of_mem (f := (a :: ·)) ih)
    · simpa [subsets, ha] using
        (List.mem_append_left ((subsets xs).map (a :: ·)) ih)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_certificate :
    ∀ s ∈ subsets old, PairRule s → Initial s ∧ (TripleRule s → Continuation s) := by
  decide +kernel

variable {α : Type} [DecidableEq α] {k : Key α}

def group (key : Key α) (a : α) := project key a old

theorem mem_group {c : Char} {a : α} :
    c ∈ group k a ↔ c ∈ z13 ∧ k c = a := by
  simp [group, project, old]

theorem group_subset (a : α) : group k a ∈ subsets old :=
  filter_in_subsets old (fun c => decide (k c = a))

theorem retain_short (a : α) : retain (group k a) z13 = project k a z13 := by
  apply List.filter_congr
  intro c h
  simp [mem_group, h]

theorem pair_rule (h : Solo k) (a : α) : PairRule (group k a) := by
  intro u hu v hv ne collision
  obtain ⟨_, ku⟩ := mem_group.mp hu
  obtain ⟨seen, kv⟩ := mem_group.mp hv
  obtain ⟨cycle, unique, first⟩ := h a
  have erased : retain [u,v] (project k a z13) = retain [u,v] z13 := by
    unfold retain project
    rw [List.filter_filter]
    apply List.filter_congr
    intro c _
    by_cases hc : c ∈ [u,v]
    · simp at hc
      rcases hc with rfl | rfl <;> simp [ku, kv]
    · simp [hc]
  have common : Common (retain [u,v] z13) [] := by
    rw [← erased]
    refine ⟨retain [u,v] cycle, unique.sublist List.filter_sublist, filter_fragment _ first,
      0, [], [], rfl⟩
  have both : v ∈ retain [u,v] z13 := by simp [retain, seen]
  exact ne (doubled common (.inl collision) (.inl both)).symm

theorem triple_rule (h : ObeysTriples k) (a : α) : TripleRule (group k a) := by
  intro n hook
  obtain ⟨m,z⟩ := h ((mem_group.mp n).2.trans (mem_group.mp hook).2.symm)
  exact ⟨fun c => m ((mem_group.mp n).2.trans (mem_group.mp c).2.symm),
         fun c => z ((mem_group.mp n).2.trans (mem_group.mp c).2.symm)⟩

theorem solo_iff : Solo k ↔ ∀ a, PairRule (group k a) := by
  constructor
  · exact pair_rule
  · intro h a
    have valid := (local_certificate _ (group_subset a) (h a)).1
    rw [← retain_short a]
    exact ⟨_, valid.1, 3, valid.2⟩

theorem common_old (s : Solo k) (t : ObeysTriples k) (a : α) :
    Common (project k a z13) (retain (group k a) z32) := by
  obtain ⟨left, right⟩ := local_certificate _ (group_subset a) (pair_rule s a)
  rw [← retain_short a]
  exact ⟨_, left.1, ⟨3, left.2⟩, ⟨2, right (triple_rule t a)⟩⟩

end Zodiac.Rotation
