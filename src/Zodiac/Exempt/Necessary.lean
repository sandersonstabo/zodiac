import Zodiac.Exempt.Rules

namespace Zodiac.Exempt

open Rotation Runs Window Inverse
open Whole (reading)
open Connected (rotates)

set_option maxRecDepth 32768
set_option maxHeartbeats 96000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {l : Links} {u v w x y z e : Word} {i j n : Nat} {a b c : Char}

theorem must (q : accepts l y k) (h : a ∈ minimum l y) : ¬ rotates k a := by
  rw [minimum,List.mem_eraseDups,List.mem_append] at h
  rcases h with h|h
  · exact forced q.1 h
  rw [additional,List.mem_append] at h
  rcases h with h|h
  · split at h
    · have p := q.2.1 ‹_›
      rw [List.mem_singleton,resolved q.1 (by decide +kernel)] at h
      subst a
      intro r
      have t := sameClass (w:=['N','L']) (by simp [p]) r
      exact (by decide +kernel : 'N' ≠ 'L')
        (doubled (a:='N') (b:='L') t (.inl (by decide +kernel)) (.inr (by decide +kernel))).symm
    contradiction
  split at h
  · have p := q.2.2.1 ‹_›
    rw [List.mem_singleton,resolved q.1 (by decide +kernel)] at h
    subst a
    intro r
    have t := sameClass (w:=['0','P']) (by simp [p]) r
    exact (by decide +kernel : '0' ≠ 'P')
      (doubled (a:='0') (b:='P') t (.inl (by decide +kernel)) (.inr (by decide +kernel))).symm
  contradiction

theorem required (q : accepts l y k) (f : permitted k e) : minimum l y ⊆ e := by
  intro a m
  exact Classical.byContradiction (fun h => must q m (f a h))

end Zodiac.Exempt
