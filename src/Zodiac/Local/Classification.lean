import Zodiac.Local.Restriction
import Zodiac.Local.Cycles
import Zodiac.Local.Irredundant
import Zodiac.Local.Budget

namespace Zodiac.Local

open Rotation Window Inverse
open Grammar (Expr Shape choices term fitting connects present)

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad d : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {p q : Expr} {m : Shape} {s : String}

theorem discard {profile : Runs.SizeProfile} (h : fits k profile) : cyclic k profile := by
  intro c
  obtain ⟨w,n,e,_,a⟩ := h c
  exact ⟨w,n,e,a⟩

theorem forget {extend : Bool} (e : simultaneous pad extend x y) : longOnly pad y := by
  obtain ⟨k,⟨a,_,_,_⟩,rfl,f,g⟩ := e
  refine ⟨k,rfl,?_,discard f,discard g⟩
  intro c m
  obtain ⟨s,h,rfl⟩ := List.mem_map.mp m
  exact a s (List.mem_append_right _ h)

theorem classification : Alone := by
  intro pad m s hs
  constructor
  · rintro ⟨y,a,f,p,g⟩
    obtain ⟨e,r,_⟩ := restriction _ (applies _ _ a) _ _ f hs p g
    exact ⟨e,r⟩
  intro z
  obtain ⟨_,y,⟨a,f,p⟩,g⟩ := (Grammar.conjunction pad false m s hs).mpr z
  exact ⟨y,forget a,f,p,g⟩

end Zodiac.Local
