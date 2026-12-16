import Zodiac.Forward.Existence
import Zodiac.Forward.Seam
import Zodiac.Forward.And

namespace Zodiac.Forward

open Rotation Runs Counting Window Inverse Terms
open Grammar (Expr choices term)

set_option maxRecDepth 8192
set_option maxHeartbeats 94000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend : Bool} {u v w x y z : Word} {i j n : Nat} {a b : Char}
variable {q p : Expr} {d : String}

theorem classification : Classification := by
  intro pad extend s
  constructor
  · obtain ⟨i,q,d,p,w⟩ := s
    rintro ⟨hq,hd,hp,e,x,y,z,g⟩
    rcases pieces e with ⟨u,m,rfl⟩|⟨u,m,rfl⟩|f
    · exact leftConclusion z g m hq hd hp
    · exact rightConclusion z g m hq hd hp
    exact (cross z g f hd).elim
  intro h
  rcases List.mem_append.mp h with u|v
  · obtain ⟨_,m,rfl⟩ := List.mem_map.mp u
    exact canAnd m
  cases extend with
  | true => exact (List.not_mem_nil v).elim
  | false =>
    change s ∈ plusList.map plusForm at v
    obtain ⟨_,m,rfl⟩ := List.mem_map.mp v
    exact canPlus m

theorem distinct (pad extend : Bool) :
    ∀ s ∈ catalog pad extend, s.2.2.2.2 ≠ front s.2.1 ++ tail s.2.2.1 s.2.2.2.1 := by
  cases pad <;> cases extend <;> decide +kernel

theorem tight : Tight := by
  intro pad extend i q d p w h
  exact distinct _ _ _ ((classification ..).mp h)

theorem count : Count := by
  intro pad extend
  cases pad <;> cases extend <;> decide +kernel

end Zodiac.Forward
