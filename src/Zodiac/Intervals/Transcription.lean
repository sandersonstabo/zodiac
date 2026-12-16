import Zodiac.Intervals.Endpoints

namespace Zodiac.Intervals

open Profiles

def positions (s : List Char) (x : Char) :=
  (List.range s.length).filter fun i => s[i]? == some x

def repeated (s : List Char) (k : Nat) :=
  (s.eraseDups.map (positions s)).filter fun p => p.length == k

def pairSites (s : Six) :=
  let (q,(c,d),w) := s
  let (i,j,k) := ends d q.e q.f w
  [[q.a,i],[q.b,j],[c,k]]

def pairPart (s : Nine) : Six := (s.1,s.2.1,s.2.2.1)

def triplePart (s : Nine) : Cells :=
  let (x,t) := s.2.2.2
  [x,x+t,x+2*t]

def shared (s t : List Char) :=
  (List.range t.length).filter fun j => s.contains (t.getD j ' ')

def SourceMatch : Prop :=
  z13.length = 13 ∧ z32.length = 32 ∧
  z13.eraseDups.length = 8 ∧ z32.eraseDups.length = 29 ∧
  repeated z13 2 = pairSites (pairPart observedShort) ∧
  repeated z13 3 = [triplePart observedShort] ∧
  repeated z32 2 = pairSites observedLong ∧
  repeated z32 1 = singletons.map (fun x => [x]) ∧
  shared z13 z32 = actualSites ∧
  (actualSites.map fun j => z32.getD j ' ') = ['[','A','M','E','z'] ∧
  (z13++z32).eraseDups.length = 32

set_option maxHeartbeats 3000000 in
theorem sourceMatch : SourceMatch := by
  unfold SourceMatch
  decide +kernel

end Zodiac.Intervals
