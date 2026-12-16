import Zodiac.Projection.Witnesses

namespace Zodiac.Amend

open Rotation Runs Counting Window Inverse Terms Projection
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 58000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

def possible (pad extend : Bool) (x u v : Word) :=
  ∃ y r t, simultaneous pad extend x y ∧ position y u r ∧ position y v t ∧ apart u v r t

def replaceAt (pad extend side : Bool) (i : Nat) (x : Word) :=
  i < (unitAt side).length ∧ ∃ b ∈ Partial.alphabet, b ≠ atPos (unitAt side) i ∧
    possible pad extend x (if side then angle.set i b else angle)
      (if side then distance else distance.set i b)

def nearby (pad extend : Bool) (x : Word) :=
  admits pad extend true x ∨ ∃ side i, replaceAt pad extend side i x

def base (pad extend : Bool) (k : Key Char) :=
  basic pad extend (signs.map k) ∧ k 'A' ∈ long

def openD (extend : Bool) (k : Key Char) := 'D' ∉ (signs.map k).take (leadingCount extend)

def room (pad : Bool) (k : Key Char) :=
  ∃ b ∈ lone pad, b ≠ 'C' ∧ b ∉ signs.map k

def root (k : Key Char) := (signs.map k).take 6

def sideRoom (pad : Bool) (k : Key Char) := room pad k ∨ 'L' ∉ root k ∨
  k 'M' = 'O' ∨ k '[' = 'O' ∨ (k 'A' = 'S' ∧ k '[' = 'E' ∧ 'O' ∉ root k)

def lateH (pad extend : Bool) (k : Key Char) :=
  k 'E' = 'I' ∧ k 'N' = 'N' ∧ k 'z' = 'C' ∧
  (extend = true → k 'K' = 'E') ∧ k 'K' ≠ 'S' ∧ k '0' ≠ 'S' ∧
  (room pad k ∨ 'L' ∉ root k ∨ 'O' ∉ root k)

def changedC (pad : Bool) (k : Key Char) :=
  ('H' ∉ signs.map k ∧ sideRoom pad k) ∨
  (k 'M' = 'H' ∧ k '[' = 'N') ∨ (k 'E' = 'H' ∧ k 'N' = 'E' ∧ k 'z' = 'S')

def changedH (pad extend : Bool) (k : Key Char) := 'C' ∉ signs.map k ∨ lateH pad extend k

def changedN (pad : Bool) (k : Key Char) :=
  room pad k ∧ 'H' ∉ signs.map k ∧ k 'M' = 'C' ∧ k '[' = 'I'

def changedD (k : Key Char) := 'C' ∉ signs.map k ∧ 'H' ∉ signs.map k

def SingleD : Prop :=
  ∀ pad extend k, replaceAt pad extend true 2 (z13.map k) ↔ base pad extend k ∧ changedD k

def SingleC : Prop :=
  ∀ pad extend k, replaceAt pad extend false 2 (z13.map k) ↔
    base pad extend k ∧ openD extend k ∧ changedC pad k

def SingleH : Prop :=
  ∀ pad extend k, replaceAt pad extend false 3 (z13.map k) ↔
    base pad extend k ∧ openD extend k ∧ changedH pad extend k

def NewN : Prop :=
  ∀ pad extend k, replaceAt pad extend false 1 (z13.map k) ∧ ¬ admits pad extend true (z13.map k) ↔
    base pad extend k ∧ openD extend k ∧ changedN pad k

def ThreeSuffice : Prop :=
  ∀ pad extend x, nearby pad extend x ↔ replaceAt pad extend true 2 x ∨
    replaceAt pad extend false 2 x ∨ replaceAt pad extend false 3 x

def FullRule : Prop :=
  ∀ pad extend k, nearby pad extend (z13.map k) ↔
    base pad extend k ∧ (changedD k ∨ (openD extend k ∧ (changedC pad k ∨ changedH pad extend k)))

end Zodiac.Amend
