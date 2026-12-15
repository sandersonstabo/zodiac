import Zodiac.Counting.Placements

namespace Zodiac.Counting

open Misprint Completion Rotation

variable {stock : Bool} {p q : Placement} {g k : Key Char} {w : Word}

def compatible (p q : Placement) :=
  ∀ i ∈ words p, ∀ j ∈ words q, i.1 = j.1 → i.2 = j.2

instance (p q : Placement) : Decidable (compatible p q) := by unfold compatible;infer_instance

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

theorem overlapTable : ∀ p ∈ survivors, ∀ q ∈ survivors,
    p.1 < q.1 → p.2 = q.2 → compatible p q →
    p.2 = 2 ∧ (p.1,q.1) ∈ pairs := by decide +kernel

theorem pairBounds : ∀ v ∈ pairs, v.1 < 18 ∧ 18 ≤ v.2 ∧
    possible (v.1,2) ∧ possible (v.2,2) ∧ pair v ∈ trials := by decide +kernel

theorem alignedInches (hp : possible p) (a : Match stock p [] w) (b : Match stock q [] w) :
    p.2 = q.2 := by
  obtain ⟨g,⟨u,_⟩,rfl⟩ := a
  obtain ⟨k,⟨v,_⟩,eq⟩ := b
  have pin : 17+p.2 ∈ long := by
    have bound := permitted hp
    rw [mem_long]
    unfold layout at bound
    omega
  have left := (u.1.only _ pin).mpr rfl
  have right := (agreed eq _ pin).trans left
  exact Nat.add_left_cancel ((v.1.only _ pin).mp right)

theorem sameUnits (hp : possible p) (a : Match stock p [] w) (b : Match stock q [] w) :
    compatible p q := by
  obtain ⟨g,⟨u,_⟩,rfl⟩ := a
  obtain ⟨k,⟨v,_⟩,eq⟩ := b
  intro i hi j hj e
  have bound : i.1 ∈ long := inBounds (permitted hp) i ((spell _).symm ▸ hi)
  rw [← u.1.words _ hi,← v.1.words _ hj,← e]
  exact agreed eq.symm _ bound

theorem mustPair (hp : possible p) (hq : possible q) (lt : p.1 < q.1)
    (a : Match stock p [] w) (b : Match stock q [] w) :
    p.2 = 2 ∧ q.2 = 2 ∧ (p.1,q.1) ∈ pairs := by
  have same := alignedInches hp a b
  obtain ⟨s,h⟩ := overlapTable p (survivor hp) q (survivor hq) lt same (sameUnits hp a b)
  exact ⟨s,same.symm.trans s,h⟩

theorem laterEqual (hp : possible p) (hq : possible q) (lp : 18 ≤ p.1) (lq : 18 ≤ q.1)
    (a : Match stock p [] w) (b : Match stock q [] w) : p = q := by
  by_cases first : p.1 < q.1
  · have left := (pairBounds _ (mustPair hp hq first a b).2.2).1
    omega
  by_cases second : q.1 < p.1
  · have right := (pairBounds _ (mustPair hq hp second b a).2.2).1
    omega
  exact Prod.ext (by omega) (alignedInches hp a b)

end Zodiac.Counting
