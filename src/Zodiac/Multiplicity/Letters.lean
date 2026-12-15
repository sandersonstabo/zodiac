import Zodiac.Multiplicity.Branches
import Zodiac.Partial.Lookup
import Zodiac.Interior.Statements

namespace Zodiac.Multiplicity

open Rotation Partial Clues

def unused (banned : Word) := alphabet.filter (fun a => !banned.contains a)

def frequent (k : Key Char) := alphabet.filter fun a => decide (1 < (project k a z13).length)

def colors (k : Key Char) := (unused (frequent k ++ repeats.map k)).take 17

def pool (k : Key Char) := (unused (old.map k ++ Interior.labels)).take 9

theorem left (ban : Word) : 26 ≤ ban.length + (unused ban).length := by
  have nd : alphabet.Nodup := by decide +kernel
  have s : alphabet.filter ban.contains ⊆ ban := by
    intro c hc
    simpa using (List.mem_filter.mp hc).2
  have len := (List.filter_sublist.nodup nd).length_le_of_subset s
  have both := split_length alphabet ban.contains
  rw [show alphabet.length = 26 by decide +kernel] at both
  unfold unused
  omega

theorem distinct (ban : Word) (n : Nat) : ((unused ban).take n).Nodup :=
  (List.take_sublist _ _).nodup (List.filter_sublist.nodup (by decide +kernel : alphabet.Nodup))

theorem outside {ban : Word} {n : Nat} {a : Char} (h : a ∈ (unused ban).take n) :
    a ∈ alphabet ∧ a ∉ ban := by
  have h' : a ∈ unused ban := (List.take_sublist _ _).subset h
  simpa [unused] using h'

theorem twice (k : Key Char) (choices s : Word) (nd : choices.Nodup)
    (seen : ∀ a ∈ choices, 1 < (project k a s).length) : 2*choices.length ≤ s.length := by
  induction choices generalizing s with
  | nil => simp
  | cons a cs ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp nd
    let rest := s.filter fun i => !decide (k i = a)
    have also : ∀ b ∈ cs, 1 < (project k b rest).length := by
      intro b hb
      have ne : a ≠ b := fun h => fresh (h.symm ▸ hb)
      have eq : project k b rest = project k b s := by
        unfold project rest
        rw [List.filter_filter]
        apply List.filter_congr
        intro i _
        by_cases e : k i = b <;> simp [e,Ne.symm ne]
      rw [eq]
      exact seen b (List.mem_cons_of_mem _ hb)
    have lower := ih rest unique also
    have two := seen a (by simp)
    have sum : (project k a s).length + rest.length = s.length := split_length _ _
    rw [List.length_cons]
    omega

theorem colorCount (k : Key Char) : (colors k).length = 17 := by
  have lower := twice k (frequent k) z13
    (List.filter_sublist.nodup (by decide +kernel : alphabet.Nodup))
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  rw [show z13.length = 13 by decide +kernel] at lower
  have h := left (frequent k ++ repeats.map k)
  rw [List.length_append,List.length_map,show repeats.length = 3 by decide +kernel] at h
  rw [colors,List.length_take,Nat.min_eq_left (by omega)]

theorem colorSafe {k : Key Char} {a : Char} (h : a ∈ colors k) :
    a ∈ alphabet ∧ (project k a z13).length ≤ 1 ∧ ∀ j ∈ repeats, k j ≠ a := by
  obtain ⟨ha,banned⟩ := outside h
  have small : ¬1 < (project k a z13).length := by
    intro often
    exact banned (List.mem_append_left _ (List.mem_filter.mpr ⟨ha,decide_eq_true often⟩))
  exact ⟨ha,by omega,fun i hi e => banned (List.mem_append_right _
    (List.mem_map.mpr ⟨i,hi,e⟩))⟩

theorem poolCount (k : Key Char) : (pool k).length = 9 := by
  have h := left (old.map k ++ Interior.labels)
  rw [List.length_append,List.length_map,show old.length = 8 by decide +kernel,
    show Interior.labels.length = 9 by decide +kernel] at h
  rw [pool,List.length_take,Nat.min_eq_left (by omega)]

def Fresh (s : Word) (k : Key Char) (a : Char) :=
  a ∈ alphabet ∧ ∀ j ∈ s, k j ≠ a

theorem poolSafe {m : Mask} {k : Key Char} (agree : Matches k m) (named : values m ⊆ Interior.labels)
    (a : Char) (ha : a ∈ pool k) : Fresh (frozen m) k a := by
  obtain ⟨upper,absent⟩ := outside ha
  refine ⟨upper,?_⟩
  intro j hj eq
  apply absent
  rcases List.mem_append.mp hj with seen | other
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨j,by simpa [old] using seen,eq⟩)
  obtain ⟨b,h⟩ := sign_iff.mp other
  have eb : b = a := (agree (j,b) h).symm.trans eq
  exact List.mem_append_right _ (named (value_iff.mpr ⟨j,eb ▸ h⟩))

end Zodiac.Multiplicity
