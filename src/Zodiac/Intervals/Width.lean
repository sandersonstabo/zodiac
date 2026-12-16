import Zodiac.Intervals.Endpoints
import Zodiac.Precedence.Arrangements

namespace Zodiac.Intervals

open Counting Precedence

theorem overlapBound : OverlapBound := by
  unfold OverlapBound
  omega

theorem sumSpan {q : Outer} {c d n : Nat} (h : linked n q c d) (o : Order) :
    q.a+q.b+c+distance q c d o = d+q.e+q.f := by
  unfold linked at h
  cases o <;> simp only [distance,ends] <;> omega

def far (n : Nat) (q : Outer) (o : Order) : Bool :=
  let front := decide (q.b+n ≤ q.f+2)
  let back := decide (q.a+n ≤ q.e+2)
  match o with
  | .xyz => false
  | .xzy => front
  | .yxz => back
  | .yzx => front || back
  | .zxy | .zyx => decide (q.a+n ≤ q.f+2)

theorem enough {q : Outer} {c d n : Nat} (h : linked n q c d) (o : Order) :
    wide n q c d o ↔ far n q o = true := by
  unfold linked at h
  cases o <;> simp [wide,far,ends] <;> omega

theorem edge {q : Outer} {c d n : Nat} {o : Order} (h : linked n q c d)
    (w : wide n q c d o) : q.a+n ≤ q.f+2 := by
  rw [enough h] at w
  unfold linked at h
  cases o <;> simp [far] at w <;> omega

def frame (n : Nat) (q : Outer) :=
  q.a < q.b ∧ q.b+3 ≤ q.e ∧ q.e < q.f ∧ q.f < n ∧ q.a+n ≤ q.f+2

def middle (q : Outer) (t : Location) :=
  q.b < t.1 ∧ t.1 < t.2 ∧ t.2 < q.e

theorem decompose (q : Outer) (c d n : Nat) (o : Order) :
    linked n q c d ∧ wide n q c d o ↔
    frame n q ∧ middle q (c,d) ∧ far n q o = true := by
  constructor
  · rintro ⟨h,w⟩
    have endsOk := edge h w
    refine ⟨?_,?_,(enough h o).mp w⟩ <;> simp only [frame,middle] <;> unfold linked at h <;> omega
  rintro ⟨h,m,v⟩
  have link : linked n q c d := by
    unfold frame at h
    change q.b < c ∧ c < d ∧ d < q.e at m
    unfold linked
    omega
  exact ⟨link,(enough link _).mpr v⟩

end Zodiac.Intervals
