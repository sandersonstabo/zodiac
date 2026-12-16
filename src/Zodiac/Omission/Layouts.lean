import Zodiac.Omission.Statements

namespace Zodiac.Omission

open Rotation Runs Counting Window Inverse Terms Projection Amend
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 38000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

open Amend.Form

def inner : Form := ⟨'S',"EEE","OOOT","INHESRADIAN",false⟩
def lastL : Form := ⟨'L',"EEE","ETTS","RADIANSOOIN",false⟩
def lastO : Form := ⟨'O',"EEE","ETTS","RADIANSLOIN",false⟩

theorem checkInner : inner.correct 'S' 'O' 0 0 false := by decide +kernel
theorem checkL : lastL.free 'L' 0 true := by decide +kernel
theorem checkO : lastO.free 'O' 0 true := by decide +kernel

theorem placeMid (base : base pad extend k) (d : openD extend k) (m : mid k) :
    possible pad extend (z13.map k) angle lessC := by
  obtain ⟨a,nh,no⟩ := m
  have good : inner.correct (k 'A') 'O' 0 0 false := a.symm ▸ checkInner
  have ready := regular base d good
    ⟨(absent no).1,(absent no).2,fun ne => (ne a.symm).elim,fun _ => nh,by simp [inner]⟩
  obtain ⟨z,v⟩ := find base
  refine ⟨_,19,14,simultaneousForm ready v,⟨by decide +kernel,?_⟩,⟨by decide +kernel,rfl⟩,by decide +kernel⟩
  change ['R','A','D','I','A','N',k 'A'] = angle
  rw [a];rfl

end Zodiac.Omission
