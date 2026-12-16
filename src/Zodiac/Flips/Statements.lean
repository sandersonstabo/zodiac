import Zodiac.LastRow.Borders
import Zodiac.Reversal.Route

namespace Zodiac.Flips

open Rotation Grammar LastRow
open Inverse (atPos)

set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 4096

variable {w u v t r : Word} {x y : Char} {k : Key Char} {i j n : Nat} {b : Bool}

def order (i j : Nat) :=
  ((Reversal.template.filter fun p => p != i+1 && p != j+1).map fun p =>
    (p-1) - (if i+1 < p then 1 else 0) - (if j+1 < p then 1 else 0))

def projected (i j : Nat) := (order i j).map fun p => atPos z32 p

def coordinate (u : Word) :=
  u.length = 32 ∧ atPos u 31 = '9' ∧
  (atPos u 1 = '9' ∨ atPos u 2 = '9' ∨
  atPos u 0 = '9' ∧ atPos u 1 = 'C' ∧ atPos u 20 = 'C')

instance (u : Word) : Decidable (coordinate u) := by unfold coordinate; infer_instance

def paper (w : Word) := source w ∨ ∃ a : Char, w = "RADIANSAND".toList ++ [a] ++ "INCHES".toList

def Physical : Prop :=
  Reversal.File ∧ ∀ i j : Nat, i < j → j < 34 →
  ∀ w, paper w → ∀ k : Key Char, (projected i j).map k ≠ w ++ suffix

def openings := ["A","AN","EIGHT","EIGHTEEN","EIGHTY","ELEVEN","FIFTEEN","FIFTY","FIVE","FORTY",
  "FOUR","FOURTEEN","HALF","NINE","NINETEEN","NINETY","ONE","POINT","SEVEN","SEVENTY","SIX",
  "SIXTEEN","SIXTY","TEN","THIRTEEN","THIRTY","THREE","TWELVE","TWENTY","TWO","ZERO","RADIANS"]

def tokens := (openings ++ (List.range 101).map toString).map String.toList

def last (a b c : Bool) :=
  orient a "ALONG".toList ++ orient b "THE".toList ++ orient c "RADIANS".toList

def Individual : Prop :=
  ∀ u ∈ tokens, ∀ f a b c : Bool, ∀ v : Word, (orient f u ++ v).length = 17 →
    ∀ k : Key Char, z32.map k ≠ (orient f u ++ v) ++ last a b c

end Zodiac.Flips
