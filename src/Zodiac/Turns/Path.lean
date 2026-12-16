import Zodiac.Turns.Limits

namespace Zodiac.Turns

open Rotation Clues

theorem separate {r : Word} {a b : Char} (ha : a ∈ r) (ne : a ≠ b) :
    r.idxOf a ≠ r.idxOf b := by
  intro eq
  have h := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
  simp only [eq,List.getElem_idxOf] at h
  exact ne h.symm

theorem advance {r : Word} {a b c : Char} (ha : a ∈ r) (hb : b ∈ r) (hc : c ∈ r)
    (x : a ≠ c) (y : b ≠ c) (h : jump r a b = 0) : jump r c a < jump r c b := by
  have na := List.idxOf_lt_length_of_mem ha
  have nb := List.idxOf_lt_length_of_mem hb
  have nc := List.idxOf_lt_length_of_mem hc
  have neq := separate ha x
  have other := separate hb y
  unfold jump at *
  dsimp only at h ⊢
  split at h <;> split <;> split <;> omega

theorem increasing {r : Word} {c : Char} (hc : c ∈ r) (s : Word) (sub : s ⊆ r)
    (gone : c ∉ s) (perfect : (gaps r s).sum = 0) :
    s.Pairwise (fun a b => jump r c a < jump r c b) := by
  induction s with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b q =>
      have tail := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
        (fun h => gone (List.mem_cons_of_mem _ h)) (by
          rw [gaps,List.sum_cons] at perfect
          omega)
      have fst := advance (a := a) (b := b) (sub (by simp)) (sub (by simp)) hc
        (fun h => gone (by simp [h])) (fun h => gone (by simp [h])) (by
          rw [gaps,List.sum_cons] at perfect
          omega)
      refine List.pairwise_cons.mpr ⟨?_,tail⟩
      intro z hz
      rcases List.mem_cons.mp hz with eq | inside
      · rwa [eq]
      exact Nat.lt_trans fst ((List.pairwise_cons.mp tail).1 z inside)

theorem monotone (r xs ys : Word) :
    (gaps r xs).sum ≤ (gaps r (xs ++ ys)).sum := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    cases t with
    | nil => exact Nat.zero_le _
    | cons b q => exact Nat.add_le_add_left ih _

theorem suffix (r xs ys : Word) :
    (gaps r ys).sum ≤ (gaps r (xs ++ ys)).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a t ih =>
    rw [List.cons_append]
    cases e : t ++ ys with
    | nil => rwa [e] at ih
    | cons b q =>
      rw [e] at ih
      exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem segmentForces {w : Schedule} (h : CoversAll w) {a : Char} (c b : Char)
    (same : w.key c = a) (member : c ∈ z32) (s : Word) (inside : ∃ u t, z32 = u ++ (s ++ t))
    (off : c ∉ s) (dup : 2 ≤ s.count b) (other : w.key b = a) : 1 ≤ skips w a z32 := by
  obtain ⟨u,t,eq⟩ := inside
  have hc : c ∈ wheel w a :=
    List.mem_filter.mpr ⟨h.2.2.1 (List.mem_append_right _ member),decide_eq_true same⟩
  have sub : project w.key a s ⊆ wheel w a := by
    intro q hq
    obtain ⟨is,letter⟩ := List.mem_filter.mp hq
    have i : q ∈ z32 := by rw [eq]; exact List.mem_append_right _ (List.mem_append_left _ is)
    exact List.mem_filter.mpr ⟨h.2.2.1 (List.mem_append_right _ i),letter⟩
  have gone : c ∉ project w.key a s := fun e => off (List.mem_filter.mp e).1
  by_cases perfect : (gaps (wheel w a) (project w.key a s)).sum = 0
  · have nd : (project w.key a s).Nodup :=
      (increasing hc _ sub gone perfect).imp (by intro x y lt eq; subst y; exact Nat.lt_irrefl _ lt)
    have le := List.nodup_iff_count.mp nd b
    unfold project at le
    rw [List.count_filter (by simp [other])] at le
    omega
  have v := monotone (wheel w a) (project w.key a s) (project w.key a t)
  have ext := suffix (wheel w a) (project w.key a u) (project w.key a (s ++ t))
  unfold skips
  rw [eq,project,List.filter_append]
  apply Nat.le_trans _ ext
  unfold project
  rw [List.filter_append]
  exact Nat.le_trans (by omega : 1 ≤ (gaps (wheel w a) (project w.key a s)).sum) v

theorem repeatForces {w : Schedule} (h : CoversAll w) {a : Char} (c b : Char)
    (same : w.key c = a) (member : c ∈ z32) (s : Word) (initial : ∃ t, z32 = s ++ t)
    (off : c ∉ s) (dup : 2 ≤ s.count b) (other : w.key b = a) : 1 ≤ skips w a z32 := by
  obtain ⟨t,eq⟩ := initial
  exact segmentForces h c b same member s ⟨[],t,eq⟩ off dup other

end Zodiac.Turns
