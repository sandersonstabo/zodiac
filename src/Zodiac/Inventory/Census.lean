import Zodiac.Inventory.Patterns

namespace Zodiac.Inventory

open Rotation Alphabet

variable {α : Type} [DecidableEq α] {k : Key α} {p : Pattern} {n : Nat}

def passes (g : Pattern) := g.all fun s => decide (TripleRule s)

def joint := allPatterns.filter passes
def byCost (n : Nat) := joint.filter fun g => price g == n

theorem group_in (key : Key α) (c : Char) (h : c ∈ z13) :
    group key (key c) ∈ pattern key := by
  apply List.mem_map.mpr
  exact ⟨key c, List.mem_eraseDups.mpr (List.mem_map_of_mem (List.mem_eraseDups.mpr h)), rfl⟩

theorem has (key : Key α) (c : Char) (s : Word) :
    (pattern key).contains (c :: s) = (classOf key c == c :: s) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem, beq_iff_eq]
  change _ ↔ group key (key c) = _
  constructor
  · intro member
    obtain ⟨a, _, eq⟩ := List.mem_map.mp member
    change group key a = _ at eq
    have seen : c ∈ group key a := by rw [eq]; simp
    rw [(mem_group.mp seen).2, eq]
  · intro eq
    have seen : c ∈ group key (key c) := by rw [eq]; simp
    exact eq ▸ group_in key c (mem_group.mp seen).1

theorem costs (key : Key α) : price (pattern key) = required key := by
  simp only [price, required, spareClass, hookAlone, has]

theorem compatible : passes (pattern k) = true ↔ ObeysTriples k := by
  simp only [passes, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h eq
    have triple := h _ (group_in k 'N' (by decide +kernel))
      (mem_group.mpr ⟨by decide +kernel,rfl⟩) (mem_group.mpr ⟨by decide +kernel,eq.symm⟩)
    exact ⟨fun e => triple.1 (mem_group.mpr ⟨by decide +kernel,e.symm⟩),
           fun e => triple.2 (mem_group.mpr ⟨by decide +kernel,e.symm⟩)⟩
  · intro h g mem
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
    exact triple_rule h a

theorem joint_exact (p : Pattern) :
    p ∈ joint ↔ ∃ key : Key (Fin 26), Extendable key ∧ pattern key = p := by
  unfold joint
  rw [List.mem_filter, exact_patterns]
  constructor
  · rintro ⟨⟨key,s,rfl⟩,ok⟩
    exact ⟨_, (extension key).mpr ⟨s,compatible.mp ok⟩,rfl⟩
  · rintro ⟨key,h,rfl⟩
    obtain ⟨s,t⟩ := necessary h
    exact ⟨⟨key,s,rfl⟩,compatible.mpr t⟩

theorem by_cost (p : Pattern) (n : Nat) :
    p ∈ byCost n ↔ ∃ key, minimumAt key n ∧ pattern key = p := by
  unfold byCost
  rw [List.mem_filter, joint_exact, beq_iff_eq]
  constructor
  · rintro ⟨⟨key,h,rfl⟩,eq⟩
    rw [costs] at eq
    obtain ⟨s,t⟩ := necessary h
    subst n
    exact ⟨_, ⟨(exactCost key _).mpr ⟨s,t,Nat.le_refl _⟩,fun _ sol => (minimum sol).2.2⟩, rfl⟩
  · rintro ⟨key,⟨sol,least⟩,rfl⟩
    obtain ⟨s,t,le⟩ := minimum sol
    rw [costs]
    exact ⟨⟨_,(extension key).mpr ⟨s,t⟩,rfl⟩,Nat.le_antisymm le
      (least _ ((exactCost key _).mpr ⟨s,t,Nat.le_refl _⟩))⟩

theorem split (p : Pattern) : p ∈ byCost 1 ++ byCost 2 ++ byCost 3 ↔ p ∈ joint := by
  simp only [List.mem_append, byCost, List.mem_filter, beq_iff_eq]
  have bound : price p = 1 ∨ price p = 2 ∨ price p = 3 := by
    unfold price
    generalize p.contains ['['] = first
    generalize (p.contains ['E'] || p.contains ['z'] || p.contains ['K'] ||
      p.contains ['K','[']) = second
    cases first <;> cases second <;> decide
  grind

theorem cost_distinct (n : Nat) : (byCost n).Nodup :=
  distinct.sublist (List.filter_sublist.trans List.filter_sublist)

theorem total_distinct : (byCost 1 ++ byCost 2 ++ byCost 3).Nodup := by
  simp only [List.nodup_append, cost_distinct, true_and, List.mem_append]
  simp only [byCost, List.mem_filter, beq_iff_eq]
  grind

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem totals : (byCost 1).length = 34 ∧ (byCost 2).length = 131 ∧
    (byCost 3).length = 65 ∧ joint.length = 230 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem widths : ∀ p ∈ joint, p.length + price p ≤ 9 := by decide +kernel

def profile (groups : Nat) :=
  [1,2,3].map fun n => ((byCost n).filter fun g => g.length == groups).length

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
theorem distribution : [3,4,5,6,7,8].map profile =
    [[0,0,1], [0,6,29], [4,67,33], [19,52,2], [10,6,0], [1,0,0]] := by
  decide +kernel

theorem census : Census := by
  obtain ⟨c1,c2,c3,_⟩ := totals
  exact ⟨_,_,_,_, distinct, cost_distinct 1, cost_distinct 2, cost_distinct 3,
    size, c1, c2, c3, exact_patterns, (by_cost · 1), (by_cost · 2), (by_cost · 3),
    fun p => (split p).trans (joint_exact p), total_distinct⟩

end Zodiac.Inventory
