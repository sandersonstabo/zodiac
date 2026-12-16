import Zodiac.Attestation.Classification

namespace Zodiac.Outside

open Rotation Runs Window Inverse
open Conjunction (begins target)
open Attestation (present lexicon first second)
open Forward (Near edits clean)

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend two : Bool} {p q u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char} {ws vs ls rs : List Word}

def fits (pad extend : Bool) (form : Option Char) (ws : List Word) (x y : Word) :=
  form ∈ Conjunction.menu pad ∧ present pad extend form ws x ∧ simultaneous pad extend x y ∧
  Terms.position y (target form) (begins form)

def beginning (y : Word) := y.take 8
def ending (y : Word) := y.drop 25

def Shapes : Prop :=
  ∀ pad extend form ws x y, fits pad extend form ws x y →
    (beginning y).count 'O' = 3 ∧ atPos y 0 = 'O' ∧ atPos y 5 = 'C' ∧
    atPos y 7 ∈ "FS".toList ∧ atPos y 1 = atPos y 31 ∧ (ending y).take 5 = "OUTWE".toList

def exact (w : Word) := ∃ vs, vs ⊆ lexicon ∧ vs.flatten = w
def relaxed (w : Word) := ∃ vs, vs ⊆ lexicon ∧ Near w vs.flatten

def Opening : Prop :=
  ∀ pad extend form ws x y, fits pad extend form ws x y → ¬exact (beginning y)

def Closing : Prop :=
  ∀ pad extend form ws x y, fits pad extend form ws x y → exact (ending y) →
    extend = false ∧ (ending y = "OUTWELL".toList ∨ pad = true ∧ ending y = "OUTWEEK".toList)

def Extra : Prop :=
  ∀ pad extend form ws x y, fits pad extend form ws x y →
    relaxed (beginning y) → exact (ending y) →
    pad = true ∧ extend = false ∧ ending y = "OUTWEEK".toList ∧ atPos y 1 = 'K'

end Zodiac.Outside
