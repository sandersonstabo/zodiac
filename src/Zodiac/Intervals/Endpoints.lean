import Zodiac.Intervals.Statements

namespace Zodiac.Intervals

open Counting

inductive Order
  | xyz | xzy | yxz | yzx | zxy | zyx
deriving DecidableEq, Repr

structure Outer where
  a : Nat
  b : Nat
  e : Nat
  f : Nat
deriving DecidableEq, Repr

def ends (d e f : Nat) : Order → Nat × Nat × Nat
  | .xyz => (d,e,f)
  | .xzy => (d,f,e)
  | .yxz => (e,d,f)
  | .yzx => (e,f,d)
  | .zxy => (f,d,e)
  | .zyx => (f,e,d)

def linked (n : Nat) (q : Outer) (c d : Nat) :=
  q.a < q.b ∧ q.b < c ∧ c < d ∧ d < q.e ∧ q.e < q.f ∧ q.f < n

def wide (n : Nat) (q : Outer) (c d : Nat) (w : Order) :=
  let t := ends d q.e q.f w
  q.a+n ≤ t.1+2 ∨ q.b+n ≤ t.2.1+2 ∨ c+n ≤ t.2.2+2

def distance (q : Outer) (c d : Nat) (w : Order) :=
  let t := ends d q.e q.f w
  (t.1-q.a) + (t.2.1-q.b) + (t.2.2-c)

abbrev Six := Outer × Location × Order

def longTest (n minSpan : Nat) (s : Six) :=
  let (q,(c,d),w) := s
  linked n q c d ∧ wide n q c d w ∧ minSpan ≤ distance q c d w

def arithmetic (q : Outer) (c d start step : Nat) :=
  let finish := start + 2*step
  0 < step ∧ finish < 13 ∧ start < d ∧ c < finish ∧
    ∀ x ∈ [start,start+step,finish], x ∉ [q.a,q.b,c,d,q.e,q.f]

abbrev Nine := Outer × Location × Order × Location

def shortTest (s : Nine) :=
  let (q,(c,d),w,(start,step)) := s
  linked 13 q c d ∧ wide 13 q c d w ∧ arithmetic q c d start step ∧
    28 ≤ distance q c d w + 2*step

def observedLong : Six := (⟨0,1,25,31⟩,(5,13),.yzx)

def observedShort : Nine := (⟨0,2,11,12⟩,(7,10),.yxz,(4,2))

def LongCounts : Prop :=
  longTest 32 63 observedLong ∧
  Size (longTest 32 0) 164052 ∧
  Size (longTest 32 50) 119604 ∧
  Size (longTest 32 63) 32565 ∧
  Size (fun t => longTest 32 63 t ∧ t.2.2 = .yzx) 2769

def ShortCounts : Prop :=
  shortTest observedShort ∧
  Size shortTest 3276 ∧
  Size (fun t => shortTest t ∧ t.2.2.1 = .yxz) 308

def OverlapBound : Prop :=
  ∀ n a b c d e f s : Nat, a < b → b < c → d < e → e < f → f < n →
    a+b+c+s = d+e+f → s+c+4 ≤ 2*n+d ∧ (63 ≤ s → n = 32 → c+3 ≤ d)

end Zodiac.Intervals
