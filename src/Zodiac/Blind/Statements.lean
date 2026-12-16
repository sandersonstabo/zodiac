import Zodiac.Lapses.Statements

namespace Zodiac.Blind

open Lapses

abbrev Guess := Nat × Char
abbrev Penalty := Char → Nat
abbrev Rows := Nat → Char → Nat

def source (p : Guess) := literal.getD (p.1-1) ' '

def stream (p : Guess) (edited : Bool) (letter : Char) : List Char :=
  (((raw.zip literal).take 272).zipIdx 1).filterMap fun ((s,c),i) =>
    let here := i == p.1
    if (if here && edited then p.2 else c) = letter then
      some (if here then ' ' else s)
    else none

def rows (p : Guess) (edited : Bool) (letter : Char) : Rows := fun i s =>
  ((stream p edited letter).zipIdx).countP fun v =>
    v.2 % (pool letter).length == i && v.1 != ' ' && v.1 != s

def cost (m : Rows) (i : Nat) : List Char → Nat
  | [] => 0
  | c::cs => m i c + cost m (i+1) cs

def energy (p : Guess) (edited : Bool) (left right : List Char) :=
  cost (rows p edited (source p)) 0 left + cost (rows p edited p.2) 0 right

def Valid (p : Guess) (left right : List Char) :=
  left.Perm (pool (source p)) ∧ right.Perm (pool p.2)

def Improves (p : Guess) :=
  pool p.2 ≠ [] ∧ ∃ left right, Valid p left right ∧
    ∀ l r, Valid p l r → energy p true left right < energy p false l r

def priced (m : Rows) (fee : Penalty) (signs : List Char) (i : Nat) : List Char → Bool
  | [] => true
  | c::cs => (signs.all fun z => m i c + fee c ≤ m i z + fee z) &&
      priced m fee signs (i+1) cs

def Optimal : Prop :=
  ∀ (m : Rows) (fee : Penalty) (signs order : List Char),
    order.Perm signs → priced m fee signs 0 order = true →
    ∀ alternative : List Char, alternative.Perm signs → cost m 0 order ≤ cost m 0 alternative

def book : List Guess :=
  [(98,'S'),(106,'Q'),(107,'C'),(108,'S'),(111,'I'),(112,'V'),(147,'S'),
   (232,'E'),(233,'T'),(247,'W'),(263,'S'),(265,'A')]

def contemporary : List Guess :=
  [(98,'S'),(106,'D'),(107,'C'),(108,'S'),(111,'I'),(112,'V'),(147,'S'),
   (232,'E'),(233,'T'),(263,'S'),(265,'A')]

def writer : List Guess :=
  [(98,'S'),(106,'D'),(107,'C'),(108,'S'),(111,'I'),(112,'V'),(114,'N'),(147,'S'),
   (232,'E'),(233,'T'),(263,'S'),(265,'A')]

def longer : List Guess :=
  [(106,'Q'),(107,'C'),(108,'S'),(111,'I'),(112,'V'),(233,'T'),(263,'S'),(265,'A'),(266,'A')]

def five : List Guess := [(98,'S'),(108,'S'),(147,'S'),(233,'T'),(265,'A')]
def four : List Guess := [(108,'S'),(233,'T'),(265,'A'),(266,'A')]

def Exact (screen kept : List Guess) :=
  ∀ p, p ∈ kept ↔ p ∈ screen ∧ Improves p

def Selection : Prop :=
  Exact book five ∧ Exact contemporary five ∧ Exact writer five ∧ Exact longer four

end Zodiac.Blind
