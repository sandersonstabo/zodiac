import Zodiac.Exchanges.Limits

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

theorem listed : (m,r,a,b) ∈ catalog ↔
    m ∈ Alternatives.close ∧ r ∈ slots m ∧ a ∈ letters m ∧ b = lead m := by
  simp only [catalog,items,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨_,h,_,j,_,v,rfl,rfl,rfl,rfl⟩
    exact ⟨h,j,v,rfl⟩
  rintro ⟨h,j,v,rfl⟩
  exact ⟨m,h,r,j,a,v,rfl,rfl,rfl,rfl⟩

theorem totals : Totals := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have one : Alternatives.close.Nodup := by decide +kernel
  have data : ∀ s ∈ Alternatives.close, (slots s).Nodup ∧ (letters s).Nodup := by decide +kernel
  refine List.pairwise_flatMap.mpr ⟨?_,List.Pairwise.imp ?_ one⟩
  · intro s hs
    obtain ⟨sites,removed⟩ := data s hs
    refine List.pairwise_flatMap.mpr ⟨?_,List.Pairwise.imp ?_ sites⟩
    · intro j _
      exact ndMap removed (by simp)
    intro i j diff q h w k eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp k
    exact diff (congrArg (fun e : Item => e.2.1) eq)
  intro s w diff x h y k eq
  obtain ⟨_,_,c⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,d⟩ := List.mem_flatMap.mp k
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp c
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp d
  exact diff (congrArg Prod.fst eq)

end Zodiac.Exchanges
