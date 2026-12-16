import Zodiac.Floating.Walk

namespace Zodiac.Floating

open Rotation Runs Window Inverse

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {joint : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}

theorem spacing : steps (project k a z32) n ↔ gaps k a n := by
  constructor
  · intro h d hd b
    obtain ⟨hi,hj,lt,eq⟩ := instances d hd
    rw [Inverse.atIndex hi,Inverse.atIndex hj] at eq
    rw [aligned hi] at b
    obtain ⟨x,xe⟩ := atRank (k := k) hi b
    obtain ⟨y,ye⟩ := atRank (k := k) hj ((congrArg k eq.symm).trans b)
    exact h _ _ x y (strictlyOrdered hi b lt) (xe.trans (eq.trans ye.symm))
  intro h i j hi hj lt eq
  obtain ⟨x,hx,ka,xi,xe⟩ := source hi
  obtain ⟨y,hy,_,yj,ye⟩ := source hj
  have d := allPairs hx hy (reflected lt xi yj) (by rw [xe,ye,eq])
  have g := h _ d (by rw [aligned hx,ka])
  dsimp only at g
  rwa [xi,yj] at g

def inner := "Ok[AMf8?".toList

theorem rangeOrder :
    gaps k a n ↔
      (a = k 'C' → n = ((z32.take 25).map k).count a) ∧
      (a = k '9' → ((z32.take 1).map k).count a + n = ((z32.take 31).map k).count a) ∧
      (a = k 'O' → n = (inner.map k).count a) := by
  have e : (z32.take 13).map k = (z32.take 5).map k ++ inner.map k := rfl
  have h (i : Nat) : rank k a z32 i = ((z32.take i).map k).count a := by
    rw [rankCount,List.map_take]
  have c : atPos (z32.map k) 0 = k 'C' := rfl
  have p : atPos (z32.map k) 1 = k '9' := rfl
  have t : atPos (z32.map k) 5 = k 'O' := rfl
  simp only [gaps,Inverse.pairs,List.forall_mem_cons,List.not_mem_nil,false_implies,
    forall_const, and_true,c,p,t,h,e,List.count_append,Nat.add_left_cancel_iff]
  simp only [List.take_zero,List.map_nil,List.count_nil,Nat.zero_add]
  grind

end Zodiac.Floating
