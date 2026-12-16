import Zodiac.Intervals.Frames
import Zodiac.Columns.Population

namespace Zodiac.Intervals

open Counting Precedence

def delta (q : Outer) (t : Nat) := max 1 (t+q.a+q.b-q.e-q.f)

def side (q : Outer) (t : Nat) := q.e - delta q t - (q.b+1)

def triangle (k : Nat) := k * (k+1) / 2

def allowed (q : Outer) (t : Nat) (u : Location) :=
  middle q u ∧ q.a+q.b+u.1+t ≤ u.2+q.e+q.f

theorem triangular (k a z : Nat) (room : a+k ≤ z ∨ k = 0)
    (tight : z ≤ a+k) :
    2*((List.range' a k).map (fun x => z-x)).sum = k*(k+1) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    specialize ih (a+1) (by omega) (by omega)
    rw [List.range'_succ,List.map_cons,List.sum_cons,Nat.mul_add,Nat.succ_mul k (k+1+1)]
    rw [Nat.mul_succ k (k+1)]
    omega

theorem area (q : Outer) (t : Nat) : Size (allowed q t) (triangle (side q t)) := by
  let lo := q.b+1
  let hi := q.e-delta q t
  let row := fun c d => c+delta q t ≤ d ∧ d < q.e
  have rows (c : Nat) (_ : c ∈ band lo hi) : Size (row c) (hi-c) := by
    refine ⟨band (c+delta q t) q.e,distinct _ _,?_,fun d => between⟩
    rw [band,List.length_range']
    unfold hi
    omega
  have sum := together (distinct lo hi) row (fun c => hi-c) rows
  have eq : ((band lo hi).map (fun x => hi-x)).sum = triangle (side q t) := by
    have total := triangular (hi-lo) lo hi (by omega) (by omega)
    change ((List.range' lo (hi-lo)).map (fun x => hi-x)).sum = (hi-lo)*(hi-lo+1)/2
    omega
  rw [eq] at sum
  apply sum.transport
  rintro ⟨c,d⟩
  simp only [between,lo,hi,row,delta,allowed,middle]
  omega

def amount (n t : Nat) (keep : Order → Bool) (q : Outer) :=
  triangle (side q t) * (options n q keep).length

def longSum (n t : Nat) (keep : Order → Bool) :=
  ((boxes n).map (amount n t keep)).sum

theorem countLong (n t : Nat) (keep : Order → Bool) :
    Size (fun s => longTest n t s ∧ keep s.2.2 = true) (longSum n t keep) := by
  let test := fun q => fun s : Location × Order =>
    allowed q t s.1 ∧ s.2 ∈ options n q keep
  have rows (q : Outer) (_ : q ∈ boxes n) : Size (test q) (amount n t keep q) := by
    have w : Size (fun o => o ∈ options n q keep) (options n q keep).length :=
      ⟨_,optionsNd _ _ _,rfl,fun _ => Iff.rfl⟩
    exact (area q t).prod w
  apply (together (boxesNd n) test _ rows).transport
  rintro ⟨q,⟨c,d⟩,w⟩
  simp only [inBoxes,test,allowed,inOptions,longTest]
  constructor
  · rintro ⟨valid,⟨⟨mid,big⟩,far,ok⟩⟩
    obtain ⟨link,wide⟩ := (decompose q c d n w).mpr ⟨valid,mid,far⟩
    have h := sumSpan link w
    exact ⟨⟨link,wide,by omega⟩,ok⟩
  rintro ⟨⟨link,wide,h⟩,ok⟩
  obtain ⟨valid,mid,far⟩ := (decompose q c d n w).mp ⟨link,wide⟩
  have eq := sumSpan link w
  exact ⟨valid,⟨mid,by omega⟩,far,ok⟩

end Zodiac.Intervals
