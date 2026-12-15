import Zodiac.Capacities.Numbers

namespace Zodiac.Capacities

open Rotation Alphabet

set_option maxRecDepth 16384
set_option maxHeartbeats 25000000
set_option synthInstance.maxSize 4096

def claims := [('A',"CGLMOSV".toList),('N',"CGLMV".toList),
    ('0',"CGMV".toList),('M',"CGLMV".toList)]

def examples : List Reading :=
  [[2,0,6,1,12,3,21,4],[6,0,2,1,21,3,12,4],[12,0,21,1,2,3,6,4],
   [21,0,12,1,6,3,2,4],[11,0,2,1,6,3,11,11],[2,0,11,11,6,11,12,1],
   [14,14,2,14,6,14,12,0],[18,18,2,18,6,18,12,0]]

def assign (w : Reading) : Key Letter := fun c => w.getD (old.idxOf c) 0

theorem reachable :
    ∀ entry ∈ claims, ∀ a ∈ entry.2, ∃ w ∈ examples, letter (assign w entry.1) = a := by
  decide +kernel

theorem valid : ∀ w ∈ examples, (∀ a ∈ List.finRange 26, PairRule (group (assign w) a)) ∧
    ObeysTriples (assign w) ∧ Limits .both (assign w) := by
  unfold ObeysTriples Limits
  decide +kernel

theorem upper :
    ∀ g ∈ subsets old, PairRule g → TripleRule g → ∀ entry ∈ claims, entry.1 ∈ g →
    ∀ i ∈ List.finRange 26, accepts .both g i = true → letter i ∈ entry.2 := by
  decide +kernel

theorem support : Support := by
  intro c xs h a
  change (c,xs) ∈ claims at h
  constructor
  · intro mem
    obtain ⟨w,hw,eq⟩ := reachable _ h a mem
    obtain ⟨good,triple,limits⟩ := valid w hw
    exact ⟨assign w,(extension _).mpr ⟨solo_iff.mpr (fun i => good i (by simp)),triple⟩,limits,eq⟩
  · rintro ⟨k,ext,limits,rfl⟩
    have hc : c ∈ z13 := by
      have hh : ∀ e ∈ claims, e.1 ∈ z13 := by decide +kernel
      exact hh _ h
    exact upper _ (group_subset (k c)) (pair_rule ((extension k).mp ext).1 _)
      (triple_rule ((extension k).mp ext).2 _) _ h
      (mem_group.mpr ⟨hc,rfl⟩) (k c) (by simp) (limits c hc)

end Zodiac.Capacities
