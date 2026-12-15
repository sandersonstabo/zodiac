import Zodiac.Inventory.Statements
import Zodiac.Alphabet.Cost

namespace Zodiac.Inventory

open Rotation Alphabet

variable {α : Type} [DecidableEq α] {k : Key α}

def enumerate : Nat → Word → List Pattern
  | _, [] => [[]]
  | 0, _ :: _ => []
  | n + 1, a :: xs =>
    (subsets xs).flatMap fun tail =>
      if PairRule (a :: tail) then
        (enumerate n (xs.filter fun d => !(tail.contains d))).map ((a :: tail) :: ·)
      else []

def allPatterns := enumerate 8 old

theorem finds (h : Solo k) (n : Nat) (xs : Word) (bound : xs.length ≤ n)
    (full : ∀ c ∈ xs, project k (k c) xs = group k (k c)) :
    (xs.map k).eraseDups.map (group k) ∈ enumerate n xs := by
  induction n generalizing xs with
  | zero =>
    have : xs = [] := by simpa using bound
    subst xs
    simp [enumerate]
  | succ n ih =>
    cases xs with
    | nil => simp [enumerate]
    | cons a xs =>
      let tail := project k (k a) xs
      let keep := fun c => !(k c == k a)
      have first : group k (k a) = a :: tail := by
        rw [← full a (by simp)]
        simp [project, tail]
      have rest : (xs.filter fun d => !(tail.contains d)) = xs.filter keep := by
        apply List.filter_congr
        intro c hc
        simp [tail, project, hc, keep]
        exact Bool.eq_iff_iff.mpr (by simp)
      have shorter : (xs.filter keep).length ≤ n := by
        have le := List.length_filter_le keep xs
        simp at bound
        omega
      have closed : ∀ c ∈ xs.filter keep, project k (k c) (xs.filter keep) = group k (k c) := by
        intro c hc
        obtain ⟨seen, yes⟩ := List.mem_filter.mp hc
        have ne : k c ≠ k a := by simpa [keep] using yes
        rw [← full c (by simp [seen])]
        unfold project
        rw [List.filter_filter, List.filter_cons]
        simp only [decide_eq_true_eq, ite_eq_right (Ne.symm ne)]
        apply List.filter_congr
        intro d _
        by_cases eq : k d = k c <;> simp [eq, keep, ne]
      have valid := pair_rule h (k a)
      rw [first] at valid
      rw [List.map_cons, List.eraseDups_cons, List.filter_map, List.map_cons, first]
      apply List.mem_flatMap.mpr
      refine ⟨tail, filter_in_subsets _ _, ?_⟩
      simp only [valid, rest, ite_eq_left]
      exact List.mem_map_of_mem (ih _ shorter closed)

theorem covers (h : Solo k) : pattern k ∈ allPatterns :=
  finds h 8 old (by decide +kernel) (fun _ _ => rfl)

def representative (p : Pattern) (c : Char) : Fin 26 := Fin.ofNat 26 (p.findIdx (·.contains c))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
theorem size : allPatterns.length = 255 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
theorem distinct : allPatterns.Nodup := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
theorem actual : ∀ p ∈ allPatterns,
    pattern (representative p) = p ∧ ∀ a, PairRule (group (representative p) a) := by
  decide +kernel

theorem exact_patterns (p : Pattern) :
    p ∈ allPatterns ↔ ∃ key : Key (Fin 26), Solo key ∧ pattern key = p := by
  constructor
  · intro member
    obtain ⟨eq, valid⟩ := actual p member
    exact ⟨_, solo_iff.mpr valid, eq⟩
  · rintro ⟨key,h,rfl⟩
    exact covers h

end Zodiac.Inventory
