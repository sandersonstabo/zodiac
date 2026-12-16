import Zodiac.Terms.Tight

namespace Zodiac.Terms

open Rotation Runs Counting Window Inverse
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}

open Numbers (names)
open Clues (Mark Mask Matches)

def neighbor (l d : String) (b u c v : Word) :=
  (b = l.toList ∧ c = d.toList ∧ changes u v) ∨
    (u = angle ∧ v = distance ∧
     (b ∈ swaps l.toList ∧ c = d.toList ∨ b = l.toList ∧ c ∈ swaps d.toList))

def ordered (b u c v : Word) (r t : Nat) :=
  b.length ≤ r ∧ c.length ≤ t ∧
    (r + u.length + c.length ≤ t ∨ t + v.length + b.length ≤ r)

def spelling (extend : Bool) (l d : String) (b u c v : Word) (r t : Nat) (x y : Word) :=
  l ∈ names ∧ d ∈ names ∧ neighbor l d b u c v ∧ ordered b u c v r t ∧
    simultaneous false extend x y ∧ position y b (r-b.length) ∧ position y u r ∧
    position y c (t-c.length) ∧ position y v t

def trio (l d : String) (b u c v : Word) (r t : Nat) :=
  b = l.toList ∧ c = d.toList ∧ d = "TWO" ∧ u = angle ∧ v = extra ∧ t = 26 ∧
    (l = "FIVE" ∧ r = 15 ∨ l = "SEVEN" ∧ r = 16 ∨ l = "ELEVEN" ∧ r = 16)

def Three : Prop :=
  ∀ extend l d b u c v r t, (∃ x y, spelling extend l d b u c v r t x y) ↔
    extend = false ∧ trio l d b u c v r t

def ForcedLetters : Prop :=
  ∀ extend l d b u c v r t x y, spelling extend l d b u c v r t x y →
  x.take 5 = "OINCE".toList ∧ atPos y 0 = 'O' ∧ atPos y 1 = 'S' ∧ atPos y 5 = 'V'

def simpleMark (a : Mark) :=
  a.2 ∈ band false a.1 ∧ a.2 ∈ useBoth false

def pairMark (p q : Mark) :=
  (p.1 = 'A' → q.1 = 'C' → p.2 = q.2) ∧
  (p.1 = 'O' → q.1 ∈ ['C','H'] → p.2 ≠ q.2) ∧
  (p.2 ∈ ['W','H'] → p.1 ≠ q.1 → p.2 ≠ q.2)

def printAt (w : Word) (i : Nat) := (z32.drop i).zip w

def allowedAt (w : Word) (i : Nat) :=
  i+w.length ≤ 32 ∧ ∀ a ∈ printAt w i, simpleMark a

def rails (m : Mask) := ∀ a ∈ m, ∀ b ∈ m, pairMark a b

def blocksMask (b u c v : Word) (r t : Nat) :=
  printAt b (r-b.length) ++ printAt u r ++ printAt c (t-c.length) ++ printAt v t

instance (w : Word) (i : Nat) : Decidable (allowedAt w i) := by
  unfold allowedAt simpleMark
  infer_instance

instance (m : Mask) : Decidable (rails m) := by
  unfold rails pairMark
  infer_instance

instance (b u c v : Word) (r t : Nat) : Decidable (ordered b u c v r t) := by
  unfold ordered
  infer_instance

instance (l d : String) (b u c v : Word) (r t : Nat) : Decidable (trio l d b u c v r t) := by
  unfold trio
  infer_instance

def places (w : Word) := (List.range 33).filter (fun i => decide (allowedAt w i))

def numbersAt (r : Nat) :=
  names.filter (fun a => decide (a.length ≤ r ∧ allowedAt a.toList (r-a.length)))

def testedNames (u v : Word) :=
  ∀ r ∈ places u, ∀ t ∈ places v,
    (r + u.length + 3 ≤ t ∨ t + v.length + 3 ≤ r) →
  ∀ l ∈ numbersAt r, ∀ d ∈ numbersAt t,
    ordered l.toList u d.toList v r t →
    rails (blocksMask l.toList u d.toList v r t) → trio l d l.toList u d.toList v r t

instance (u v : Word) : Decidable (testedNames u v) := by
  unfold testedNames
  infer_instance

end Zodiac.Terms
