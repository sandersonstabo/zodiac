import Zodiac.Amend.Exclusions

namespace Zodiac.Amend

open Rotation Runs Counting Window Inverse Terms Projection
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 58000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

structure Form where
  nine : Char
  start : String
  gap : String
  rest : String
  far : Bool := false

namespace Form

variable {u : Form} {q d : Char}

def beginWord (u : Form) :=
  [atPos u.start.toList 0,atPos u.start.toList 1,atPos u.start.toList 2]

def inside (u : Form) :=
  [atPos u.gap.toList 0,atPos u.gap.toList 1,atPos u.gap.toList 2,atPos u.gap.toList 3]

def finalWord (u : Form) :=
  [atPos u.rest.toList 0,atPos u.rest.toList 1,atPos u.rest.toList 2,atPos u.rest.toList 3,atPos u.rest.toList 4,atPos u.rest.toList 5,atPos u.rest.toList 6,atPos u.rest.toList 7,atPos u.rest.toList 8,atPos u.rest.toList 9,atPos u.rest.toList 10]

def common (u : Form) := [u.nine] ++ u.beginWord ++ u.inside ++ u.finalWord

def outside (u : Form) (extend : Bool) (d : Char) :=
  if extend then [] else if u.far then ['E'] else [d]

def ending (u : Form) (k : Key Char) (extend : Bool) (d : Char) :=
  if extend then k 'K' else if u.far then 'E' else d

def chunk (u : Form) (k : Key Char) (q : Char) :=
  [q,atPos u.gap.toList 0,k '[',k 'A',k 'M',atPos u.gap.toList 1,
   atPos u.gap.toList 2,atPos u.gap.toList 3]

def segment (u : Form) (k : Key Char) (q : Char) :=
  [k 'A',u.nine] ++ u.beginWord ++ u.chunk k q ++ [q] ++ u.finalWord

def finish (u : Form) (k : Key Char) (extend : Bool) (d : Char) :=
  [k 'E',k 'N',k 'z',k '0',u.ending k extend d]

def assemble (u : Form) (k : Key Char) (extend : Bool) (q d : Char) : Word :=
  u.segment k q ++ [k 'A'] ++ u.finish k extend d ++ [u.nine]

def writeKey (u : Form) (k : Key Char) (extend : Bool) (q d : Char) :=
  fromY (u.assemble k extend q d) (k 'K')

def family (u : Form) (k : Key Char) (extend : Bool) (q d : Char) :=
  signs.map k ++ (signs.map k).take (leadingCount extend) ++ u.outside extend d ++ u.common ++ [q]

def planOrder := "AN0KEzM[CLPW9J|#kf8?RTGX6FDVj%HO".toList

theorem shuffled : distinctSigns.Perm planOrder := by decide +kernel

theorem plan (u : Form) (k : Key Char) (extend : Bool) (q d : Char) :
    planOrder.map (u.writeKey k extend q d) = u.family k extend q d := by
  cases extend
  · change _ = signs.map k ++ (signs.map k).take 3 ++ u.outside false d ++ u.common ++ [q]
    have ha : u.outside false d = [u.ending k false d] := by simp [outside,ending];split <;> rfl
    rw [ha]
    rfl
  rfl

theorem intact (u : Form) (k : Key Char) (extend : Bool) (q d : Char) :
    signs.map (u.writeKey k extend q d) = signs.map k ∧
    holdsStart extend (u.writeKey k extend q d) ∧
    z13.map (u.writeKey k extend q d) = z13.map k ∧
    z32.map (u.writeKey k extend q d) = u.assemble k extend q d := by
  exact ⟨rfl,⟨rfl,rfl,rfl,by intro e; subst extend; rfl⟩,rfl,rfl⟩

end Form

end Zodiac.Amend
