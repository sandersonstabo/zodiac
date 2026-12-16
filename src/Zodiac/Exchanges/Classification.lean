import Zodiac.Exchanges.Balance
import Zodiac.Exchanges.Supply

namespace Zodiac.Exchanges

open Rotation Runs Counting Window Inverse Terms
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}
open Alternatives

variable {z : Word} {m : Shape}

theorem recover : occurs extend m r a b ↔ disjointBlocks m ∧ ∃ u, belongs extend m r a b u := by
  constructor
  · rintro ⟨d,x,y,z,h,u,v,one,old,new⟩
    exact ⟨d,(x,y,z),h,u,v,one,old,new⟩
  rintro ⟨d,⟨x,y,z⟩,h,u,v,one,old,new⟩
  exact ⟨d,x,y,z,h,u,v,one,old,new⟩

theorem classification : Classification := by
  intro ext m r a b
  rw [listed]
  refine ⟨limits _ _ _ _ _,?_⟩
  rintro ⟨mem,slot,ha,rfl⟩
  obtain ⟨j,seeded⟩ := full (extend:=ext) seedList supplied mem ha
  have start := (limits _ _ _ _ _ seeded).2.1
  obtain ⟨d,u,yes⟩ := recover.mp seeded
  exact recover.mpr ⟨d,exchange j r u,(reversible ext m j r a (lead m) mem start slot u yes).1⟩

end Zodiac.Exchanges
