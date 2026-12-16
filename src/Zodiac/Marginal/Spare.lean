import Zodiac.Marginal.Coincidence

namespace Zodiac.Marginal.Coincidence

open Rotation Counting

theorem locations : Locations := by
  unfold Locations
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k
  change ([k 'A',k 'E',k 'N',k 'z',k '0'] : Word) =
    [k 'C',k 'E',k 'L',k 'z',k 'P'] ↔ _
  simp

theorem slack (c : Stock) (w : Word) (lt : w.length < total c) :
    ∃ a ∈ Partial.alphabet, w.count a < c a := by
  apply Classical.byContradiction
  intro fail
  have cover : ∀ a ∈ Partial.alphabet, c a ≤ w.count a := by
    intro a ha
    exact Nat.le_of_not_lt (fun bad => fail ⟨a,ha,bad⟩)
  have cmp (xs : Word) (sub : xs ⊆ Partial.alphabet) :
      (xs.map c).sum ≤ countUse w xs := by
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons a xs ih =>
      exact Nat.add_le_add (cover a (sub (.head _))) (ih (fun _ h => sub (.tail _ h)))
  exact Nat.not_le_of_lt lt (Nat.le_trans (cmp _ (fun _ h => h))
    (usageBound w Partial.alphabet (by decide +kernel)))

set_option maxHeartbeats 650000 in
theorem extension : Extension := by
  intro c xs ys
  induction ys generalizing xs with
  | nil =>
    intro _ _ k h
    exact ⟨k,fun _ _ => rfl,by simpa using h⟩
  | cons y ys ih =>
    intro nd len k ok
    have absent : y ∉ xs := by
      intro h
      have dis := (List.nodup_append.mp nd).2.2
      exact dis y h y (.head _) rfl
    have length : (xs.map k).length < total c := by
      simp only [List.length_map,List.length_append,List.length_cons] at *
      omega
    obtain ⟨a,ha,spare⟩ := slack c _ length
    let g : Key Char := fun x => if x = y then a else k x
    have old : ∀ x ∈ xs, g x = k x :=
      fun x hx => ite_eq_right (fun eq : x = y => absent (eq ▸ hx))
    have image : (xs ++ [y]).map g = xs.map k ++ [a] := by
      rw [List.map_append,List.map_congr_left old]
      simp [g]
    have step : room c (xs ++ [y]) g := by
      rw [room,image]
      constructor
      · intro x hx
        rcases List.mem_append.mp hx with hm|hm
        · exact ok.1 hm
        · rwa [List.eq_of_mem_singleton hm]
      · intro b
        rw [List.count_append]
        by_cases eq : a = b
        · subst b
          rw [show [a].count a = 1 by simp]
          exact spare
        · rw [List.count_eq_zero_of_not_mem (show b ∉ [a] from fun h => eq (List.eq_of_mem_singleton h).symm)]
          exact ok.2 b
    obtain ⟨l,agree,rest⟩ := ih (xs ++ [y]) (by simpa using nd) (by simpa using len) g step
    refine ⟨l,fun x hx => (agree x (List.mem_append_left _ hx)).trans (old x hx),?_⟩
    simpa using rest

end Zodiac.Marginal.Coincidence
