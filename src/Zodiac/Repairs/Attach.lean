import Zodiac.Repairs.Reduce
import Zodiac.Interior.Restrictions

namespace Zodiac.Repairs

open Rotation Clues Interior Partial

theorem attach {k : Key Char} {p : Plan} (hp : p ∈ plans)
    (ext : Extendable k) (ok : Ready k p) : CanUse k (reduce k p).mask := by
  have geo := geometry p hp
  have sub : (reduce k p).mask.Sublist p.mask := List.filter_sublist
  have unique : (signs (base k ++ (reduce k p).mask)).Nodup := by
    rw [full]
    exact ((sub.map Prod.fst).append_left Rotation.old).nodup geo.2.2.1
  have small : (base k ++ (reduce k p).mask).length ≤ 23 := by
    rw [List.length_append,base,List.length_map]
    have h := sub.length_le
    rw [geo.2.2.2.1] at h
    have n : Rotation.old.length = 8 := by decide +kernel
    omega
  have covered : z13 ⊆ signs (base k ++ (reduce k p).mask) := by
    rw [full]
    exact fun _ hi => List.mem_append_left _ (by simpa [Rotation.old] using hi)
  obtain ⟨j,valid,same,_⟩ := (criterion _ unique covered small).mpr (reducedCompatible hp ext ok)
  refine ⟨j,valid,?_,fun i hi => same i (List.mem_append_right _ hi)⟩
  intro i hi
  exact same (i,k i) (List.mem_append_left _ (List.mem_map.mpr
    ⟨i,by simpa [Rotation.old] using hi,rfl⟩))

theorem misses {k j : Key Char} {p : Plan} (hp : p ∈ plans)
    (extra : Completion k j) {q : Mark} (hq : q ∈ p.mask) (letter : q.2 ∈ repeated.map k) :
    j q.1 ≠ q.2 := by
  have geo := geometry p hp
  have outside : q.1 ∉ z13 := by
    intro bad
    have inside : q.1 ∈ Rotation.old := by simpa [Rotation.old] using bad
    exact (List.nodup_append.mp geo.2.2.1).2.2 q.1 inside q.1 (List.mem_map_of_mem hq) rfl
  obtain ⟨i,hi,hit⟩ := List.mem_map.mp letter
  have old : i ∈ z13 := (show repeated ⊆ z13 by decide +kernel) hi
  have new := Interior.inside _ geo.1 q hq
  intro matchQ
  exact different extra.1 old new (conflict i hi _ new outside)
    ((extra.2 i old).trans (hit.trans matchQ.symm))

theorem build {k : Key Char} (ext : Extendable k) :
    ∃ j, Completion k j ∧ ∃ p ∈ plans, p.mask ∈ options ∧
      ∀ q ∈ p.mask, j q.1 = q.2 ↔ q.2 ∉ repeated.map k := by
  obtain ⟨p,hp,ok⟩ := select k
  obtain ⟨j,hj,same,good⟩ := attach hp ext ok
  refine ⟨j,⟨hj,same⟩,p,hp,(geometry p hp).1,?_⟩
  intro q hq
  refine ⟨fun eq mem => misses hp ⟨hj,same⟩ hq mem eq, fun available => good q ?_⟩
  exact List.mem_filter.mpr ⟨hq,by simp [available]⟩

end Zodiac.Repairs
