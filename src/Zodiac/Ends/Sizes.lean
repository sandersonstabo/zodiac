import Zodiac.Ends.Counting

namespace Zodiac.Ends

open Rotation Counting

def positionsOf (s : Word) (i : Nat) (a : Char) :=
  (!(s.contains a) || i%2 == 1) && (!([4,6,8].contains i) || a == '0')

def frequencyAt (i : Nat) (a : Char) := z13.count a == z13.count (z13.getD i ' ')

theorem formatSize (s : Word) :
    Size (fun x => x.Perm z13 ∧ parity x s ∧ centered x) (waysFor (positionsOf s) 0 z13 13) := by
  apply (countWays (positionsOf s) 0 z13 13 rfl).transport
  intro w
  refine and_congr_right fun hp => ?_
  have len : w.length = 13 := hp.length_eq
  have rule (i : Nat) (c : Char) :
      positionsOf s (0+i) c = true ↔ (c ∈ s → i % 2 = 1) ∧ (i ∈ [4,6,8] → c = '0') := by
    have iff (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by cases a <;> cases b <;> decide
    simp only [positionsOf,Nat.zero_add,Bool.and_eq_true,iff,List.contains_iff_mem,beq_iff_eq]
  constructor
  · intro h
    refine ⟨fun i hi => ((rule _ _).mp (h _ hi)).1,?_⟩
    have get (i : Nat) (hi : i ∈ List.range 13) (h' : i ∈ [4,6,8]) : w.getD i ' ' = '0' :=
      ((rule i _).mp (h i (by rw [len]; exact hi))).2 h'
    exact ⟨get 4 (by decide) (by decide),get 6 (by decide) (by decide),get 8 (by decide) (by decide)⟩
  · rintro ⟨even,a,b,c⟩ i hi
    apply (rule i _).mpr
    refine ⟨even i hi,fun mem => ?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> assumption

theorem frequencySize :
    Size (fun x => x.Perm z13 ∧ countPattern x) (waysFor frequencyAt 0 z13 13) := by
  apply (countWays frequencyAt 0 z13 13 rfl).transport
  intro w
  refine and_congr_right fun hp => ?_
  have len : w.length = 13 := hp.length_eq
  simp only [compliant,countPattern,len,frequencyAt,Nat.zero_add,beq_iff_eq,hp.count_eq]

end Zodiac.Ends
