import Zodiac.Projection.Crossings

namespace Zodiac.Projection

open Rotation Runs Counting Window Inverse Terms
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 58000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char}

theorem possibleD : ∀ i ∈ List.range angle.length, ∀ r ∈ compatible angle i,
    i ≠ 2 → atPos z32 (r+2) ∈ middle ∨ i = 0 ∧ r = 25 :=
  by decide +kernel

theorem collision (w : witness k extend x) (p : position (z32.map k) (angle.set 0 b) 25) : False := by
  have len := (markOrder k).1
  have first : k 'E' = 'A' := relative (j := 1) p len (by simp [show angle.length = 7 from rfl])
  have next : k 'P' = 'A' := relative (j := 4) p len (by simp [show angle.length = 7 from rfl])
  have conflict := w.2.1 'E' (by decide +kernel) '0' (by decide +kernel)
    ((first.trans next.symm).trans (Inverse.starts w).2.2.1)
  exact (by decide +kernel : 'E' ≠ '0') conflict

theorem protectedD (s : simultaneous pad extend x (z32.map k))
    (w : witness k extend x) (f : fits k (small pad)) (hi : i < angle.length)
    (p : position (z32.map k) (angle.set i b) r) (ne : i ≠ 2) :
    'D' ∉ (signs.map k).take (leadingCount extend) := by
  rcases possibleD _ (List.mem_range.mpr hi) _ (wild s p) ne with m|⟨rfl,rfl⟩
  · have len : 2 < angle.length := by decide +kernel
    have len' : 2 < (angle.set i b).length := by simpa using len
    have good := p.1
    have inside : r+2 < z32.length := by change r+2 < 32; omega
    have eq := (relative p (markOrder k).1 len').trans (unchanged _ len ne)
    rw [aligned inside,← Inverse.atIndex inside] at eq
    exact leaveD w f m eq
  exact (collision w p).elim

theorem adapt (w : witness k extend x) (f : fits k (small pad)) (g : fits k (large pad))
    (nc : 'C' ∉ x) (nh : 'H' ∉ x) (nd : 'D' ∉ (signs.map k).take (leadingCount extend)) :
    admits pad extend true x := by
  have sub : signs.map k ⊆ x := by
    rw [← w.2.2.2]
    exact List.map_subset k (by decide +kernel)
  exact (criterion ..).mpr ⟨k,⟨needed w w f g,(pins w f g).1,fun h => nc (sub h),fun h => nh (sub h),
    fun _ => nd⟩,w.2.2.2⟩

theorem onlyFour (h : adds pad extend side i) :
    (if side then i = 2 else i = 1 ∨ i = 2 ∨ i = 3) := by
  obtain ⟨hi,x,b,_,_,⟨y,r,t,s,left,right,_⟩,no⟩ := h
  obtain ⟨k,w,rfl,f,g⟩ := s
  have read : simultaneous pad extend x (z32.map k) := ⟨k,w,rfl,f,g⟩
  cases side
  · obtain ⟨cc,hh⟩ := crossings _ _ x _ t i b hi read right
    obtain ⟨c,mem,eq⟩ := interior read left
    change i = 1 ∨ i = 2 ∨ i = 3
    apply Classical.byContradiction
    intro bad
    apply no
    exact adapt w f g (by intro hx; specialize cc hx;omega)
      (by intro hx; specialize hh hx;omega) (leaveD w f mem eq)
  change i = 2
  apply Classical.byContradiction
  intro ne
  obtain ⟨nh,nc⟩ := excludes _ _ _ _ _ read right
  exact no (adapt w f g nc nh (protectedD read w f hi left ne))

end Zodiac.Projection
