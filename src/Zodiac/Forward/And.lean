import Zodiac.Forward.Charge

namespace Zodiac.Forward

open Rotation Runs Counting Window Inverse Terms
open Grammar (Expr choices term)

set_option maxRecDepth 8192
set_option maxHeartbeats 94000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend : Bool} {u v w x y z : Word} {i j n : Nat} {a b : Char}
variable {q p : Expr} {d : String}

theorem verifyFirst (pad : Bool) :
    ∀ t ∈ corrections, ∀ r ∈ finishers t.1, ∀ a ∈ narrowSet,
      let w := testedFront t a ++ tail r.1 r.2
      eligible pad (beginAt t a) w →
      a ∈ options pad ∧ (beginAt t a,t.2.1,r.1,r.2,w) = andForm a := by
  cases pad <;> decide +kernel

theorem andMember (h : a ∈ options pad) : andForm a ∈ catalog pad extend :=
  List.mem_append_left _ (List.mem_map.mpr ⟨_,h,rfl⟩)

theorem leftConclusion (s : simultaneous pad extend x y)
    (h : Terms.position y (u ++ tail d p) i) (e : Near (front q) u)
    (hq : q ∈ choices "A") (hd : d ∈ joins) (hp : p ∈ choices "AN") :
    (i,q,d,p,u ++ tail d p) ∈ catalog pad extend := by
  have cut : 6 ≤ i + u.length := by
    have := firstSize hq
    have := (lengths e).1
    omega
  have f := splitPos h
  have rs := rightExact s f.2 cut hd hp
  obtain ⟨w,a,rfl,hc⟩ := completeFirst s f.1 e rs.1 hq
  have m := lookup rs hc
  have n := identified s f.1 hc
  have g := verifyFirst pad _ hc _ m _ n
  simp only [beginAt,testedFront,Nat.add_sub_cancel] at g
  have r := g (force s h)
  rw [r.2]
  exact andMember r.1

end Zodiac.Forward
