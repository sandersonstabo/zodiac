import Zodiac.Turns.Examples
import Zodiac.Turns.Return

namespace Zodiac.Turns

open Rotation Partial

theorem lower (f : Schedule → Char → Word → Nat) (w : Schedule) :
    f w 'A' z13 + f w 'N' z13 ≤ both f w := by
  have order : alphabet = ['A','B','C','D','E','F','G','H','I','J','K','L','M',
    'N','O','P','Q','R','S','T','U','V','W','X','Y','Z'] := by decide +kernel
  simp only [both,order,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem positive (w : Schedule) (a : Char) (s : Word) (h : 1 ≤ skips w a s) :
    1 ≤ breaks w a s := by
  have atLeast (xs : List Nat) (pos : 1 ≤ xs.sum) : 1 ≤ (xs.filter (· > 0)).length := by
    induction xs with
    | nil => simp at pos
    | cons t ts ih =>
      rw [List.sum_cons] at pos
      by_cases ht : t > 0
      · simp [ht]
      have sub := ih (by omega)
      simpa [ht] using sub
  exact atLeast _ h

theorem limits : Limits := by
  intro w x y p h
  obtain ⟨ha,hn,off⟩ := fresh h
  obtain ⟨pa,pn⟩ := paths h
  have a := extend h ha ((by decide +kernel : ∀ s ∈ pathsA, s.eraseDups.Nodup) _ pa)
  have n := extend h hn ((by decide +kernel : ∀ s ∈ pathsN, s.eraseDups.Nodup) _ pn)
  have v := earlyA (wheel w 'A') _ pa
  have u := earlyN (wheel w 'N') _ pn
  have xa : (extra p 'A').length ≤ skips w 'A' z13 := by unfold skips; omega
  have ya := Nat.le_trans ha.1 xa
  have yn : 2 ≤ skips w 'N' z13 := by
    have t := hn.1
    unfold skips
    omega
  have ba := positive _ _ _ ya
  have bn := positive w 'N' z13 (by omega)
  have lo := lower breaks w
  have hi := lower skips w
  refine ⟨ya,yn,ba,bn,by omega,by omega,?_⟩
  intro y
  specialize off y
  omega

end Zodiac.Turns
