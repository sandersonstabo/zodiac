import Zodiac.Interior.Statements
import Zodiac.Partial.Criterion

namespace Zodiac.Interior

open Rotation Clues Partial Alphabet

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

instance (m : Mask) : Decidable (Outside m) := by unfold Outside; infer_instance
deriving instance DecidableEq for Plan

def Geometry (p : Plan) :=
  p.mask ∈ options ∧ Outside p.mask ∧ (Rotation.old ++ signs p.mask).Nodup ∧
    p.mask.length = 13 ∧ values p.mask ⊆ labels ∧
    (∀ i ∈ three, ∀ a ∈ p.avoid, ∃ j ∈ z32, (j,a) ∈ p.mask ∧ ¬ NoDouble [i,j])

instance (p : Plan) : Decidable (Geometry p) := by unfold Geometry; infer_instance

theorem geometry : ∀ p ∈ plans, Geometry p := by decide +kernel

theorem conflict : ∀ i ∈ repeated, ∀ j ∈ z32, j ∉ z13 → ¬ NoDouble [i,j] := by
  decide +kernel

theorem different {k : Key Char} (valid : Cycling k)
    {i j : Char} (x : i ∈ z13) (y : j ∈ z32) (no : ¬ NoDouble [i,j]) : k i ≠ k j := by
  intro same
  have h := pair_ok (p := (i,k j)) (q := (j,k j)) valid (List.mem_append_left _ x)
    (List.mem_append_right _ y) same rfl
  exact no (by simpa [allowed] using h)

theorem necessary {k : Key Char} {m : Mask} (outer : Outside m) (fits : CanUse k m) :
    Extendable k ∧ Free k := by
  obtain ⟨other,valid,same,matchM⟩ := fits
  refine ⟨⟨other,same,valid⟩,?_⟩
  intro i hi hletter
  have old : i ∈ z13 := (show repeated ⊆ z13 by decide +kernel) hi
  obtain ⟨j,hj,fresh,h⟩ := outer (k i) hletter
  exact different valid old hj (conflict _ hi _ hj fresh) ((same _ old).trans (matchM _ h).symm)

theorem ready {k : Key Char} {p : Plan} (hp : p ∈ plans) (fits : CanUse k p.mask) : Ready k p := by
  obtain ⟨other,valid,same,matchM⟩ := fits
  intro i hi hletter
  have old : i ∈ z13 := (show three ⊆ z13 by decide +kernel) hi
  obtain ⟨j,hj,h,blocked⟩ := (geometry p hp).2.2.2.2.2 _ hi _ hletter
  exact different valid old hj blocked ((same _ old).trans (matchM _ h).symm)

end Zodiac.Interior
