import Zodiac.Whole.Enumerations
import Zodiac.Rotation.Statements

namespace Zodiac.Connected

open Rotation Runs Window Inverse
open Forward (Near)
open Whole (phrase reading)

set_option maxRecDepth 32768
set_option maxHeartbeats 94000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {u v w x y z : Word} {i j n : Nat} {a b c : Char}

def rotates (k : Key Char) (a : Char) :=
  Common (project k a z13) (project k a z32)

def Obstruction : Prop :=
  ∀ k : Key Char, ∀ w, phrase w → Near w (z32.map k) →
    ¬ rotates k (k 'M') ∨ ¬ rotates k (k 'O')

def NoRotation : Prop :=
  ∀ k : Key Char, ∀ w, phrase w → Near w (z32.map k) → ¬ Cycling k

def sole (c d : Char) :=
  ∃ k : Key Char, alphabetic k ∧ simple k ∧ reading (z32.map k) ∧ k c ≠ k d ∧
    ¬ rotates k (k c) ∧ ∀ a, a ≠ k c → rotates k a

def Sharp : Prop := sole 'O' 'M' ∧ sole 'M' 'O'

def signSites (c : Char) :=
  if c = 'M' then [0,1,2,3,4,5,6] ++ (List.range 22).map (· + 10)
  else [0,1,2,3,4] ++ (List.range 18).map (· + 14)

def hit (y : Word) (c : Char) :=
  (signSites c).any fun i => atPos y (z32.idxOf c) == atPos y i

def flagged (y : Word) := (hit y 'M',hit y 'O')

def Census : Prop :=
  ∃ l : List Word, l.Nodup ∧ (∀ y, y ∈ l ↔ reading y) ∧
    (l.map flagged).count (true,false) = 16 ∧ (l.map flagged).count (false,true) = 22 ∧
    (l.map flagged).count (true,true) = 80 ∧ (l.map flagged).count (false,false) = 0

end Zodiac.Connected
