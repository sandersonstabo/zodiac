import Zodiac.Turns.New

namespace Zodiac.Turns

open Rotation Clues Partial Covering

def pathsA := ["AA","AEA","A[A","AE[A"].map String.toList
def pathsN := ["zMM","EzMM","zM[M","EzM[M"].map String.toList

theorem paths {w : Schedule} {x y : Char} {p : Spot} (h : Exact w x y p) :
    project w.key 'A' z13 ∈ pathsA ∧ project w.key 'N' z13 ∈ pathsN := by
  have core : Matches w.key Anchors.outline :=
    fun q hq => h.2.2.1 q (List.mem_append_left _ hq)
  have a : w.key 'A' = 'A' := core ('A','A') (by decide +kernel)
  have n : w.key 'N' = 'M' := core ('N','M') (by decide +kernel)
  have z : w.key 'z' = 'N' := core ('z','N') (by decide +kernel)
  have o : w.key '0' = 'O' := core ('0','O') (by decide +kernel)
  have t : w.key 'K' = 'T' := core ('K','T') (by decide +kernel)
  have m : w.key 'M' = 'N' := core ('M','N') (by decide +kernel)
  have printed : z13 = ['A','E','N','z','0','K','0','M','0','[','N','A','M'] := by decide +kernel
  simp only [project,printed,List.filter_cons,List.filter_nil,a,n,z,o,t,m]
  constructor
  · by_cases e : w.key 'E' = 'A' <;> by_cases u : w.key '[' = 'A' <;>
      simp [e,u] <;> decide +kernel
  by_cases e : w.key 'E' = 'N' <;> by_cases u : w.key '[' = 'N' <;>
    simp [e,u] <;> decide +kernel

theorem back (s : Word) (a : Char) :
    s.length ≤ jump s a a + 1 := by
  simp [jump]
  omega

theorem twice (s : Word) (a b : Char) :
    s.length ≤ jump s a b + jump s b a + 2 := by
  unfold jump
  dsimp only
  split <;> split <;> omega

theorem three (s : Word) (a b c : Char) :
    s.length ≤ jump s a b + jump s b c + jump s c a + 3 := by
  unfold jump
  dsimp only
  split <;> split <;> split <;> omega

theorem earlyA (r s : Word) (h : s ∈ pathsA) :
    r.length ≤ (gaps r s).sum + s.eraseDups.length := by
  have shapes : pathsA = [['A','A'],['A','E','A'],['A','[','A'],['A','E','[','A']] := by decide +kernel
  rw [shapes] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact back r 'A'
  · have v := twice r 'A' 'E'
    change r.length ≤ jump r 'A' 'E' + (jump r 'E' 'A' + 0) + 2
    omega
  · have v := twice r 'A' '['
    change r.length ≤ jump r 'A' '[' + (jump r '[' 'A' + 0) + 2
    omega
  have v := three r 'A' 'E' '['
  change r.length ≤ jump r 'A' 'E' + (jump r 'E' '[' + (jump r '[' 'A' + 0)) + 3
  omega

theorem earlyN (r s : Word) (h : s ∈ pathsN) :
    r.length + 1 ≤ (gaps r s).sum + s.eraseDups.length := by
  have shapes : pathsN = [['z','M','M'],['E','z','M','M'],['z','M','[','M'],['E','z','M','[','M']] :=
    by decide +kernel
  rw [shapes] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  have u := back r 'M'
  have v := twice r 'M' '['
  rcases h with rfl | rfl | rfl | rfl
  · change r.length + 1 ≤ jump r 'z' 'M' + (jump r 'M' 'M' + 0) + 2
    omega
  · change r.length + 1 ≤ jump r 'E' 'z' + (jump r 'z' 'M' + (jump r 'M' 'M' + 0)) + 3
    omega
  · change r.length + 1 ≤ jump r 'z' 'M' + (jump r 'M' '[' + (jump r '[' 'M' + 0)) + 3
    omega
  change r.length + 1 ≤ jump r 'E' 'z' + (jump r 'z' 'M' + (jump r 'M' '[' + (jump r '[' 'M' + 0))) + 4
  omega

end Zodiac.Turns
