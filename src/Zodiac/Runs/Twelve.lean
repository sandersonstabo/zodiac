import Zodiac.Runs.Reduced
import Zodiac.Runs.Witness

namespace Zodiac.Runs

open Rotation

variable {α : Type} [DecidableEq α] {k : Key α}

def blocked (a b : Char) : Prop :=
  a ≠ b ∧ List.IsInfix [a,a] (retain [a,b] z32)

instance (a b : Char) : Decidable (blocked a b) := by unfold blocked; infer_instance

theorem longSeparation (valid : reduced k) {a b : Char} (seen : b ∈ z13 ++ z32)
    (h : blocked a b) : k a ≠ k b := by
  intro eq
  have erase (text : Word) : retain [a,b] (project k (k a) text) = retain [a,b] text := by
    unfold retain project
    rw [List.filter_filter]
    apply List.filter_congr
    intro c _
    by_cases mem : c ∈ [a,b]
    · have same : k c = k a := by
        simp at mem
        rcases mem with rfl|rfl <;> first | rfl | exact eq.symm
      simp [same]
    · simp [mem]
  have both : Common (retain [a,b] z13.eraseDups) (retain [a,b] z32) :=
    erase z13.eraseDups ▸ erase z32 ▸ filter_common (fun s => [a,b].contains s) (valid.2 (k a))
  apply h.1
  symm
  apply doubled both (.inr h.2)
  simpa [retain] using seen

def localOK (a b : Char) := (b ∈ z13 → a = b) ∧ ¬ blocked b a

instance (a b : Char) : Decidable (localOK a b) := by unfold localOK; infer_instance

theorem knownLeft {i : Nat} (m : i < 13) : left i ∈ z13 := by
  have hi : i < z13.length := m
  rw [left,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

theorem admissible (valid : reduced k) {i j : Nat} (hi : i < 13)
    (same : link k i j) : localOK (left i) (right j) :=
  ⟨fun seen => valid.1 _ (knownLeft hi) _ seen same,
   fun h => longSeparation valid (List.mem_append_left _ (knownLeft hi)) h (Eq.symm same)⟩

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 2048

theorem twelve (valid : reduced k) {i j : Nat} (r : run k i j 12) : j = 14 ∧ i < 2 := by
  obtain ⟨hi,hj,eq⟩ := r
  have prior : ∀ u ∈ List.range 2, ∀ v ∈ List.range 21,
      (∀ t ∈ List.range 12, localOK (left (u+t)) (right (v+t))) → v = 14 ∨ (u,v) = (0,13) := by
    decide +kernel
  have t := prior i (List.mem_range.mpr (by omega)) j (List.mem_range.mpr (by omega)) (by
    intro t ht
    have m := List.mem_range.mp ht
    exact admissible valid (by omega) (eq _ m))
  rcases t with t|t
  · exact ⟨t,by omega⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj t
  have e : k 'A' = k 'O' := eq 0 (by decide)
  have f : k 'A' = k 'H' := eq 11 (by decide)
  have diff : k 'O' ≠ k 'H' := longSeparation valid (by decide +kernel) (by decide +kernel)
  exact (diff (e.symm.trans f)).elim

theorem twelveSites : TwelveSites := by
  intro α inst k valid
  refine ⟨fun _ _ => twelve valid,?_,?_⟩
  · intro i j n h
    by_cases le : 13 ≤ n
    · have a := (twelve valid (part h 0 12 (by omega))).1
      have b := (twelve valid (part h 1 12 (by omega))).1
      omega
    omega
  · rintro ⟨a,b⟩
    have same : k 'A' = k 'E' := (a.2.2 0 (by decide)).trans (b.2.2 0 (by decide)).symm
    exact (by decide : 'A' ≠ 'E') (valid.1 _ (by decide +kernel) _ (by decide +kernel) same)

def broad (text : String) : Key Char := fun c =>
  text.toList.getD ((z13 ++ z32).eraseDups.idxOf c) 'Z'

def proofWord (i : Nat) := broad (if i = 0 then "ABCDEFGHAKLLLJLLLLABCDEFEGEHCLLL"
  else "ABCDEFGHGKLLLJLLLLBCDEFEGEHCALLL")

theorem bothSites : BothSites := by
  have table : ∀ i ∈ List.range 2, let f := proofWord i
    alphabetic f ∧ simple f ∧
    (∀ a ∈ ((z13 ++ z32).map f).eraseDups,
      certificate (project f a z13.eraseDups) (project f a z32)) ∧
    (∀ t ∈ List.range 12, link f (i+t) (14+t)) := by
    unfold alphabetic simple link
    decide +kernel
  intro i small
  obtain ⟨abc,sep,cert,seq⟩ := table i (List.mem_range.mpr small)
  refine ⟨proofWord i,abc,⟨sep,?_⟩,by omega,by decide,fun t ht => seq t (List.mem_range.mpr ht)⟩
  intro a
  by_cases seen : a ∈ (z13 ++ z32).map (proofWord i)
  · obtain ⟨nd,l,r⟩ := cert a (List.mem_eraseDups.mpr seen)
    exact ⟨_,nd,⟨3,l⟩,3,r⟩
  have nil : ∀ text : Word, text ⊆ z13 ++ z32 → project (proofWord i) a text = [] := by
    intro text sub
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro c mem
    obtain ⟨m,h⟩ := List.mem_filter.mp mem
    exact seen (List.mem_map.mpr ⟨c,sub m,of_decide_eq_true h⟩)
  rw [nil _ (fun _ h => List.mem_append_left _ (List.mem_eraseDups.mp h)),
      nil _ (fun _ h => List.mem_append_right _ h)]
  exact ⟨[],.nil,⟨0,[],[],rfl⟩,0,[],[],rfl⟩

end Zodiac.Runs
