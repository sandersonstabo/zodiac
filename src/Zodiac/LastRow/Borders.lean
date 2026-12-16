import Zodiac.LastRow.Sites

namespace Zodiac.LastRow

open Rotation Grammar
open Inverse (atPos)

set_option maxRecDepth 32768
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 4096

variable {v w x y z t : Word} {a b c d : Char} {k : Key Char} {f g : Bool} {i j n : Nat}

def faced (f d : Bool) := (pieces d).map (orient f)

theorem turn (f : Bool) (u s v : Word) :
    orient f (u++s++v) = if f then orient f v ++ orient f s ++ orient f u
      else orient f u ++ orient f s ++ orient f v := by
  cases f <;> simp [orient]

theorem facing (hw : source w) (f : Bool) :
    ∃ d : Bool, ∃ a ∈ faced f d, ∃ s ∈ middle.map (orient f), ∃ b ∈ faced f (!d),
      orient f w = a++s++b := by
  obtain ⟨_,d,a,m,s,h,b,l,rfl⟩ := hw
  rw [turn]
  cases f
  · exact ⟨d,_,List.mem_map_of_mem m,_,List.mem_map_of_mem h,_,List.mem_map_of_mem l,rfl⟩
  refine ⟨!d,_,List.mem_map_of_mem l,_,List.mem_map_of_mem h,_,?_,rfl⟩
  rw [Bool.not_not]
  exact List.mem_map_of_mem m

def good (f : Bool) (u : Word) :=
  2 ≤ u.length ∧ atPos u 0 ≠ 'R' ∧ atPos u 1 ≠ 'S' ∧
    (f = false → atPos u 0 = 'H' → atPos u 1 = 'A')

instance (f : Bool) (u : Word) : Decidable (good f u) := by
  unfold good
  infer_instance

theorem beginnings : ∀ f d : Bool, ∀ u ∈ faced f d, good f u := by
  intro u v
  cases u <;> cases v <;> decide +kernel

theorem align {a : Word} {d : Bool} (m : a ∈ faced f d) (h : y = a++v++z) :
    atPos y 0 = atPos a 0 ∧ atPos y 1 = atPos a 1 := by
  have l := (beginnings f d _ m).1
  rw [h,List.append_assoc]
  exact ⟨before (by omega),before (by omega)⟩

theorem borders (hw : source w) (f : Bool) :
    atPos (orient f w) 0 ≠ 'R' ∧ atPos (orient f w) 1 ≠ 'S' ∧
      (f = false → atPos (orient f w) 0 = 'H' → atPos (orient f w) 1 = 'A') := by
  obtain ⟨d,a,m,s,_,b,_,eq⟩ := facing hw f
  obtain ⟨i,j⟩ := align m eq
  rw [i,j]
  exact (beginnings f d _ m).2

theorem mustReverse (hw : source w)
    (h : Whole.stable (w++suffix) ((tape f g).map k) i) : g = true := by
  cases g
  · obtain ⟨c,q,_⟩ := borders hw f
    have r : i = index f 0 ∨ i = 25 := by
      by_cases x : i = index f 0 ∨ i = 25
      · exact x
      rw [atC hw.1 h (by omega)] at c
      have same := low hw.1 h (by decide : 17 ≤ 25) (by omega)
      cases f <;> exact (c same).elim
    have p : i = index f 1 ∨ i = 31 := by
      by_cases x : i = index f 1 ∨ i = 31
      · exact x
      rw [atNine hw.1 h (by omega)] at q
      have same := low hw.1 h (by decide : 17 ≤ 31) (by omega)
      cases f <;> exact (q same).elim
    cases f <;> simp [index] at r p <;> omega
  rfl

end Zodiac.LastRow
