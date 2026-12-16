import Zodiac.Alternatives.Minimum

namespace Zodiac.Exchanges

open Rotation Runs Counting Window Inverse Terms
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}
open Alternatives

variable {z : Word} {m : Shape}

def occurs (extend : Bool) (m : Shape) (r : Nat) (a b : Char) :=
  disjointBlocks m ∧ ∃ x y z, twoReadings extend x y z ∧ has y m ∧ has z m ∧
    change y z r ∧ atPos y r = a ∧ atPos z r = b

def slots (m : Shape) :=
  let first := m.1
  let last := m.2.1
  [2,3,4,6,10,11,12,14,15,16,17,18,19,20,21,22,23,24].filter fun j =>
    decide ((j < first ∨ first + (m.2.2.1.toList ++ angle).length ≤ j) ∧
      (j < last ∨ last + (m.2.2.2.toList ++ distance).length ≤ j) ∧
      (m.2.2.2 = "ONE" → j = 6) ∧ (m.2.2.2 = "TWO" → j < 5))

def available (m : Shape) (a : Char) :=
  let l := partialKey (form m)
  a ≠ lead m ∧ a ≠ l 'O' ∧ (visible l distinctSigns).count a < early a

instance (m : Shape) (a : Char) : Decidable (available m a) := by
  unfold available
  infer_instance

def letters (m : Shape) := if m.2.2.2 = "ONE" then ['H']
  else Partial.alphabet.filter fun a => decide (available m a)

abbrev Item := Shape × Nat × Char × Char

def items (m : Shape) := (slots m).flatMap fun r => (letters m).map fun a => (m,r,a,lead m)
def catalog : List Item := Alternatives.close.flatMap items

def Limits : Prop :=
  ∀ ext m r a b, occurs ext m r a b →
    m ∈ Alternatives.close ∧ r ∈ slots m ∧ a ∈ letters m ∧ b = lead m

def Classification : Prop :=
  ∀ ext m r a b, occurs ext m r a b ↔ (m,r,a,b) ∈ catalog

def Totals : Prop :=
  (Alternatives.close.flatMap fun m => (slots m).map (m,·)).length = 55 ∧
  (Alternatives.close.flatMap fun m => (letters m).map (m,·)).length = 313 ∧
  catalog.length = 969 ∧ catalog.Nodup

end Zodiac.Exchanges
