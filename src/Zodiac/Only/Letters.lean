import Zodiac.Only.Capacity

namespace Zodiac.Only

open Rotation Partial Covering Turns

theorem small {w : Schedule} {p : Spot} (h : holds w p) {a : Char} (ha : a ∈ limited) :
    (wheel w a).length = (alphabetFor p a).length ∧ wheel w a ⊆ alphabetFor p a := by
  have cfg := configs p.1 (choices h).1
  have nd := cfg.2.1 a ha
  have limit := cfg.1
  have eq : (p.1,9) = p := (choices h).2.symm
  rw [eq] at nd limit
  have sub := containment h a
  have ge := nd.length_le_of_subset sub
  have length : (wheel w a).length = (alphabetFor p a).length := by
    obtain ⟨i,n,m,o,_⟩ := caps h
    unfold sizes at limit
    simp only [limited,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> omega
  refine ⟨length,?_⟩
  intro c hc
  by_cases mem : c ∈ alphabetFor p a
  · exact mem
  have more := (List.nodup_cons.mpr ⟨mem,nd⟩).length_le_of_subset
    (show c :: alphabetFor p a ⊆ wheel w a from by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|inside
      · exact hc
      exact sub inside)
  rw [List.length_cons] at more
  omega

theorem indices {w : Schedule} {p : Spot} (h : holds w p) {a : Char} (ha : a ∈ limited) :
    whereIs w a = indexFor p a := by
  have all : ∀ i ∈ List.range 32, z32.getD i ' ' ∈ z32 := by decide +kernel
  have iffKey (i : Nat) (hi : i ∈ List.range 32) :
      w.key (z32.getD i ' ') = a ↔ z32.getD i ' ' ∈ alphabetFor p a := by
    constructor
    · intro key
      exact (small h ha).2 (enter h.1.1 (List.mem_append_right _ (all i hi)) key)
    intro mem
    exact of_decide_eq_true (List.mem_filter.mp (containment h a mem)).2
  unfold whereIs indexFor
  generalize eq : List.range 32 = xs at iffKey ⊢
  clear eq
  induction xs with
  | nil => rfl
  | cons i t ih =>
    simp only [List.filterMap_cons,iffKey i (by simp),
      ih (fun j hj => iffKey j (List.mem_cons_of_mem _ hj))]

theorem letters : Letters := by
  intro w p h
  rw [indices h (by decide +kernel : 'O' ∈ limited),indices h (by decide +kernel : 'M' ∈ limited),
    indices h (by decide +kernel : 'I' ∈ limited),indices h (by decide +kernel : 'N' ∈ limited)]
  obtain ⟨r,eq⟩ := choices h
  rw [eq]
  exact (configs p.1 r).2.2

end Zodiac.Only
