import Zodiac.Whole.Necessary
import Zodiac.Forward.Mask

namespace Zodiac.Whole

open Rotation Window Inverse
open Forward (Near)
open Grammar (Expr)
open Local (menu joins text headText)

set_option maxRecDepth 32768
set_option maxHeartbeats 98000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {d link : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {q p : Expr} {s : String}

def addLast (d : Bool) (u : Word) :=
  (menu (!d)).filterMap fun p =>
    let v := Grammar.term (!d) p
    let t := u.length + v.length
    if decide (31 ≤ t) && decide (t ≤ 33) && possible (u ++ v) t then some (u ++ v) else none

def portion (d : Bool) (q : Expr) := joins.flatMap fun s => addLast d (headText d q s)
def sift (d : Bool) := (menu d).flatMap (portion d)
def found := sift false ++ sift true

theorem inside (h : phrase w) (g : Near w y) (e : copiesAgree y) : w ∈ found := by
  obtain ⟨d,q,b,s,c,p,l,rfl⟩ := h
  have f := screen g e
  unfold text at *
  rw [List.length_append] at f
  have z : headText d q s ++ Grammar.term (!d) p ∈ sift d := by
    refine List.mem_flatMap.mpr ⟨q,b,List.mem_flatMap.mpr ⟨s,c,List.mem_filterMap.mpr ⟨p,l,?_⟩⟩⟩
    simp [f.1,f.2.1,f.2.2]
  cases d
  · exact List.mem_append_left _ z
  exact List.mem_append_right _ z

theorem valid (h : w ∈ sift d) : phrase w := by
  obtain ⟨q,b,g⟩ := List.mem_flatMap.mp h
  obtain ⟨s,c,a⟩ := List.mem_flatMap.mp g
  obtain ⟨p,l,r⟩ := List.mem_filterMap.mp a
  refine ⟨d,q,b,s,c,p,l,?_⟩
  dsimp only at r
  split at r
  · exact (Option.some.inj r).symm
  contradiction

end Zodiac.Whole
