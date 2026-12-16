import Zodiac.Projection.Sites

namespace Zodiac.Projection

open Rotation Runs Counting Window Inverse Terms
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 58000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char}

theorem possibleC : ∀ i ∈ List.range distance.length, ∀ t ∈ compatible distance i,
    i ≠ 2 → atPos z32 (t+2) ∈ z13 → i = 1 ∧ t = 7 ∨ i = 3 ∧ t = 26 :=
  by decide +kernel

theorem possibleH : ∀ i ∈ List.range distance.length, ∀ t ∈ compatible distance i,
    i ≠ 3 → atPos z32 (t+3) ∈ z13 → i = 2 ∧ (t = 6 ∨ t = 23) :=
  by decide +kernel

theorem overlaps (p : position (z32.map k) (distance.set i b) t)
    (j : Nat) (len : j < distance.length) (ne : i ≠ j) (eq : atPos distance j = a)
    (sole : Terms.sole k a) (m : a ∈ z13.map k) :
    atPos z32 (t+j) ∈ z13 ∧ k (atPos z32 (t+j)) = a := by
  obtain ⟨c,hc,read⟩ := List.mem_map.mp m
  rw [shared p (by simpa using len : j < (distance.set i b).length) ((unchanged j len ne).trans eq) sole read hc]
  exact ⟨hc,read⟩

theorem crossings : Crossings := by
  intro pad extend x y t i b hi s p
  have loc := wild s p
  have site := List.mem_range.mpr hi
  obtain ⟨k,h,rfl,_,q⟩ := s
  rw [← h.2.2.2]
  constructor
  · intro seen
    by_cases ne : i = 2
    · exact .inl ne
    obtain ⟨m,read⟩ := overlaps p 2 (by decide +kernel) ne rfl (loneC q) seen
    rcases possibleC _ site _ loc ne m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inr (.inl ⟨rfl,rfl,read⟩)
    exact .inr (.inr ⟨rfl,rfl,read⟩)
  intro seen
  by_cases ne : i = 3
  · exact .inl ne
  obtain ⟨m,read⟩ := overlaps p 3 (by decide +kernel) ne rfl (loneH q) seen
  obtain ⟨rfl,rfl|rfl⟩ := possibleH _ site _ loc ne m
  · exact .inr ⟨rfl,.inl ⟨rfl,read⟩⟩
  exact .inr ⟨rfl,.inr ⟨rfl,read⟩⟩

end Zodiac.Projection
