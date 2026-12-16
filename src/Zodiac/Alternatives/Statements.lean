import Zodiac.Terms.Blocks
import Zodiac.Terms.Certificates

namespace Zodiac.Alternatives

open Rotation Runs Counting Window Inverse Terms
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

def possible (p : SizeProfile) (extend : Bool) (x y : Word) :=
  ∃ k, witness k extend x ∧ z32.map k = y ∧ fits k p

def change (y z : Word) (j : Nat) :=
  j < 32 ∧ atPos y j ≠ atPos z j ∧
  ∀ i ∈ List.range 32, i ≠ j → atPos y i = atPos z i

def twoReadings (extend : Bool) (x y z : Word) :=
  possible early extend x y ∧ possible late extend x z

def oneMore (p q : SizeProfile) (y z : Word) (i j r : Nat) :=
  let a := atPos y i
  p a < q a → p a + 1 = q a ∧ i < r ∧ r < j ∧ atPos z r = a

def Increase : Prop :=
  ∀ p q y z r, copiesAgree y → copiesAgree z → cycles p y → cycles q z →
    change y z r → ∀ d ∈ pairs, oneMore p q y z d.1 d.2 r

def wordBlocks (y : Word) (r t : Nat) (a d : String) :=
  position y (a.toList ++ angle) r ∧ position y (d.toList ++ distance) t

abbrev Shape := Nat × Nat × String × String

def has (y : Word) (m : Shape) := wordBlocks y m.1 m.2.1 m.2.2.1 m.2.2.2

def disjointBlocks (m : Shape) :=
  m.2.2.1 ∈ Numbers.names ∧ m.2.2.2 ∈ Numbers.names ∧
  apart (m.2.2.1.toList ++ angle) (m.2.2.2.toList ++ distance) m.1 m.2.1

def arises (extend : Bool) (m : Shape) (n : Nat) :=
  disjointBlocks m ∧ ∃ x y z, twoReadings extend x y z ∧ has y m ∧ has z m ∧
    ((List.range 32).filter (fun i => atPos y i != atPos z i)).length = n

def drift (extend : Bool) (m : Shape) :=
  disjointBlocks m ∧ ∃ x y z j, twoReadings extend x y z ∧ has y m ∧ has z m ∧ change y z j

def further : List Shape := [(20,9,"ONE","FORTY"),(20,9,"TEN","FORTY"),(20,9,"TWO","FORTY")]

def close : List Shape := [
  (14,3,"ONE","FIVE"),(14,3,"TEN","FIVE"),(14,3,"TWO","FIVE"),
  (15,3,"ONE","FIVE"),(15,3,"TEN","FIVE"),(15,3,"TWO","FIVE"),
  (16,3,"NINE","FIVE"),(14,3,"NINETY","FIVE"),(17,3,"ONE","FIVE"),
  (17,3,"TEN","FIVE"),(14,3,"TWENTY","FIVE"),(17,3,"TWO","FIVE"),
  (16,7,"FIVE","ONE"),(16,7,"FOUR","ONE"),(17,7,"ONE","ONE"),
  (17,7,"TEN","ONE"),(17,7,"TWO","ONE"),
  (19,7,"ONE","FIVE"),(19,7,"TEN","FIVE"),(19,7,"TWO","FIVE"),
  (20,11,"TEN","TWO")]

def Forties : Prop := ∀ extend m, m ∈ further →
  ¬ drift extend m ∧ arises extend m 2

def Near : Prop := ∀ extend m, drift extend m ↔ m ∈ close

def Joint : Prop := ∀ extend m, (∃ n, arises extend m n) ↔ m ∈ close ++ further

end Zodiac.Alternatives
