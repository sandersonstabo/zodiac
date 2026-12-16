import Zodiac.Conjunction.Capacity

namespace Zodiac.Conjunction

open Rotation Runs Counting Window Inverse Terms
open Projection (finalSign extras)
open Alternatives (partialKey visible contains records kept)

set_option maxRecDepth 8192
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char}

def stock (v : Word) (extend : Bool) (b : Char) :=
  v ++ v.take (leadingCount extend) ++ extras extend b

theorem limited (h : matchesKey pad extend form k) (m : b ∈ common pad form)
    (out : b ∉ signs.map k) (a : Char) :
    (stock (signs.map k) extend b).count a ≤ capacity pad form a := by
  rw [stock,List.count_append,List.count_append,Nat.add_right_comm]
  unfold capacity
  apply Nat.add_le_add
  · have nd : (signs.map k ++ extras extend b).Nodup := by
      cases extend <;> simp [Projection.extras,h.1.2.1,List.nodup_append]
      rintro _ mem rfl
      exact out (List.mem_map_of_mem (f:=k) mem)
    rw [← List.count_append,nd.count]
    split
    · rename_i member
      have mem : a ∈ common pad form := by
        rcases List.mem_append.mp member with p|p
        · exact h.1.2.2.1 p
        cases extend
        · exact (List.mem_singleton.mp p).symm ▸ m
        cases p
      simp [mem]
    exact Nat.zero_le _
  rw [((List.take_sublist (leadingCount extend) (signs.map k)).nodup h.1.2.1).count]
  split
  · rename_i hc
    simp [withoutMiddle h hc]
  exact Nat.zero_le _

theorem covered (m : form ∈ menu pad) (h : matchesKey pad extend form k)
    (p : b ∈ reserve) (out : b ∉ signs.map k) :
    let all := stock (signs.map k) extend b ++ rest form
    all ⊆ Partial.alphabet ∧ ∀ c, all.count c ≤ sharedSize pad c := by
  intro all
  obtain ⟨good,sub,extra,funds⟩ := enough pad _ m
  have av := List.Subset.trans h.1.2.2.1 sub
  have listed : all ⊆ Partial.alphabet := by
    intro a ha
    rcases List.mem_append.mp ha with q|q
    · rcases List.mem_append.mp q with r|r
      · rcases List.mem_append.mp r with s|s
        · exact av s
        exact av (List.take_subset _ _ s)
      cases extend
      · exact (List.mem_singleton.mp r).symm ▸ sub (good p)
      cases r
    exact extra q
  refine ⟨listed,?_⟩
  intro c
  by_cases present : c ∈ all
  · unfold all
    rw [List.count_append]
    exact Nat.le_trans (Nat.add_le_add_right (limited h (good p) out c) _) (funds c (listed present))
  rw [List.count_eq_zero_of_not_mem present]
  exact Nat.zero_le _

end Zodiac.Conjunction
