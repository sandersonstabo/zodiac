import Zodiac.Intervals.Panel

namespace Zodiac.Intervals

open Counting Profiles

theorem twoMembers {s : Cells} (nd : s.Nodup) :
    2 ≤ s.length ↔ ∃ a ∈ s, ∃ b ∈ s, a ≠ b := by
  constructor
  · intro h
    match s with
    | [] => simp at h
    | [_] => simp at h
    | a::b::xs =>
      have u : a ∉ b::xs := (List.nodup_cons.mp nd).1
      exact ⟨a,by simp,b,by simp,fun eq => u (by simp [eq])⟩
  rintro ⟨a,ha,b,hb,ne⟩
  have both : [a,b].Nodup := by simp [ne]
  exact both.length_le_of_subset (by simp [List.subset_def,ha,hb])

theorem atLeastTwo {s : Cells} (nd : s.Nodup) : guarantee s 2 ↔ compulsory s := by
  constructor
  · intro h p hp
    have z := h p hp
    unfold coverage at z
    rw [twoMembers (nd.filter _)] at z
    simp only [List.mem_filter,decide_eq_true_eq] at z
    obtain ⟨a,⟨ha,u⟩,b,⟨hb,v⟩,ne⟩ := z
    exact ⟨a,ha,b,hb,ne,u,v⟩
  intro h p hp
  obtain ⟨a,ha,b,hb,ne,u,v⟩ := h p hp
  unfold coverage
  rw [twoMembers (nd.filter _)]
  exact ⟨a,List.mem_filter.mpr ⟨ha,decide_eq_true u⟩,
    b,List.mem_filter.mpr ⟨hb,decide_eq_true v⟩,ne⟩

theorem atLeastOne (s : Cells) :
    pack (one s) longer = pack (fun _ => true) longer ↔ guarantee s 1 := by
  rw [packed _ _ (by rw [countLonger]; decide)]
  simp only [longer,inWindows,one,List.any_eq_true,contains,guarantee,coverage]
  constructor
  · intro h p hp
    obtain ⟨a,ha,u⟩ := h p hp
    apply List.length_pos_iff.mpr
    intro empty
    have mem : a ∈ s.filter (fun j =>
      decide ((p.1 ≤ j ∧ j < p.1+10) ∨ (p.2 ≤ j ∧ j < p.2+9))) := List.mem_filter.mpr ⟨ha,u⟩
    rw [empty] at mem
    simp at mem
  intro h p hp
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp (h p hp))
  exact ⟨x,(List.mem_filter.mp hx).1,(List.mem_filter.mp hx).2⟩

def rate (s : Cells) : Rating :=
  let t := (expandSites s).foldl (visit units) (status units [])
  let full := pack (fun _ => true) longer
  (if t.twice = full then 2 else if t.once = full then 1 else 0,t.valid%511)

theorem earnsRate {s : Cells} (h : panel s) : earns s (rate s) := by
  unfold earns rate
  rw [after units [] _ (by simpa using expandedNd h),List.nil_append]
  unfold status
  refine ⟨?_,unitSize _⟩
  dsimp
  split
  · rename_i two
    exact ⟨(atLeastTwo (expandedNd h)).mpr ((mandatory _).mp two),maxTwo h⟩
  rename_i no
  have fails : ¬ guarantee (expandSites s) 2 :=
    fun ok => no ((mandatory _).mpr ((atLeastTwo (expandedNd h)).mp ok))
  split
  · rename_i one
    exact ⟨(atLeastOne _).mp one,fails⟩
  rename_i none
  exact ⟨fun _ _ => Nat.zero_le _,fun ok => none ((atLeastOne _).mpr ok)⟩

theorem uniqueLevel {xs : Cells} {n m : Nat} (a : level xs n) (b : level xs m) : n = m := by
  by_cases nle : n<m
  · exact False.elim (a.2 (fun p hp => Nat.le_trans nle (b.1 p hp)))
  by_cases mle : m<n
  · exact False.elim (b.2 (fun p hp => Nat.le_trans mle (a.1 p hp)))
  omega

theorem uniqueRating {s : Cells} {v : Rating} (h : panel s) (e : earns s v) :
    v = rate s := by
  have val := earnsRate h
  exact Prod.ext (uniqueLevel e.1 val.1) (e.2.unique val.2)

end Zodiac.Intervals
