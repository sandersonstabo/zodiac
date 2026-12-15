import Zodiac.Partial.Statements
import Zodiac.Rotation.Extension

namespace Zodiac.Partial

open Rotation Clues

theorem sign_iff {m : Mask} {c : Char} : c ∈ signs m ↔ ∃ a, (c,a) ∈ m := by
  simp [signs]

theorem value_iff {m : Mask} {a : Char} : a ∈ values m ↔ ∃ c, (c,a) ∈ m := by
  simp [values]

theorem fiber_iff {m : Mask} {c a : Char} : c ∈ fiber m a ↔ (c,a) ∈ m := by
  simp [fiber,signs]

theorem found {m : Mask} {c a : Char} (unique : (signs m).Nodup) :
    m.lookup c = some a ↔ (c,a) ∈ m := by
  induction m with
  | nil => simp
  | cons p t ih =>
    obtain ⟨x,b⟩ := p
    have ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    by_cases eq : c = x
    · subst x
      have absent : (c,a) ∉ t := fun h => fresh (sign_iff.mpr ⟨a,h⟩)
      simp [List.lookup,absent,eq_comm]
    · simp [List.lookup,show (c == x) = false by simp [eq],eq,ih rest]

theorem not_found {m : Mask} {c : Char} : m.lookup c = none ↔ c ∉ signs m := by
  rw [List.lookup_eq_none_iff]
  constructor
  · intro h haveSign
    obtain ⟨a,ha⟩ := sign_iff.mp haveSign
    simpa using h (c,a) ha
  · intro absent p hp
    have ne : c ≠ p.1 := fun h => absent (List.mem_map.mpr ⟨p,hp,h.symm⟩)
    simp [ne]

def Free (m : Mask) (a : Char) := a ∈ alphabet ∧ a ∉ values m

theorem spares (m : Mask) (size : m.length ≤ 23) :
    ∃ u v w, [u,v,w].Nodup ∧ Free m u ∧ Free m v ∧ Free m w := by
  let p := fun a => (values m).contains a
  let rest := alphabet.filter fun a => !p a
  have uniq : alphabet.Nodup := by decide +kernel
  have inside : alphabet.filter p ⊆ values m := by
    intro c hc
    simpa [p] using (List.mem_filter.mp hc).2
  have upper := (uniq.sublist List.filter_sublist).length_le_of_subset inside
  have bound : 3 ≤ rest.length := by
    have both := split_length alphabet p
    rw [show alphabet.length = 26 by decide +kernel] at both
    rw [values,List.length_map] at upper
    unfold rest
    omega
  have fresh : ∀ a ∈ rest, Free m a := by
    intro a h
    simpa [rest,p,Free] using h
  have distinct : rest.Nodup := uniq.sublist List.filter_sublist
  match rest with
  | [] | [_] | [_,_] => simp at bound
  | u :: v :: w :: _ =>
    refine ⟨u,v,w,?_,fresh u (by simp),fresh v (by simp),fresh w (by simp)⟩
    simp at distinct ⊢
    grind

end Zodiac.Partial
