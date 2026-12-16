import Zodiac.Local.Statements

namespace Zodiac.Local

open Rotation Window Inverse
open Grammar (Expr Shape choices term fitting connects present)

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad d : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {p q : Expr} {m : Shape} {s : String}

inductive Test where
  | inside
  | lower
  | last
  | copy
  | gap
  | count
deriving DecidableEq

def check (y : Word) : Test → Bool
  | .inside => domain.contains (atPos y 13)
  | .lower => domain.contains (atPos y 25)
  | .last => domain.contains (atPos y 31)
  | .copy => atPos y 5 == atPos y 13
  | .gap => !['L','S'].contains (atPos y 13) || ((y.drop 6).take 7).contains (atPos y 13)
  | .count => decide (y.count 'A' ≤ 4)

def allTests : List Test := [.inside,.lower,.last,.copy,.gap,.count]

def Irredundant : Prop :=
  ∀ t, ∃ (y : Word) (m : Shape), y.length = 32 ∧ y ⊆ Partial.alphabet ∧
    atPos y 0 = atPos y 25 ∧ atPos y 1 = atPos y 31 ∧
    (∀ r, check y r = true ↔ r ≠ t) ∧
    fitting m ∧ present m y ∧ connects m y "AND" ∧ m ≠ Grammar.singled

def exampleRow : Test → Word × Shape
  | .inside => ("GGGGGNGARADIANANDONEINCHGGGGGGGG".toList,7,("A",false),17,("ONE",false))
  | .lower => ("NGGGGGGGGGGGGGARADIANANDONEINCHG".toList,14,("A",false),24,("ONE",false))
  | .last => ("OHGGGGGGGGGGGGGARADIANANDONEINCH".toList,15,("A",false),25,("ONE",false))
  | .copy => ("GGGARADIANANDONEINCHGGGGGGGGGGGG".toList,3,("A",false),13,("ONE",false))
  | .gap => ("GGGGGSIXINCHESANDARADIANGGGGGGGG".toList,17,("A",false),5,("SIX",true))
  | .count => ("GGGGGCGGGANINCHANDARADIANGGGGGGG".toList,18,("A",false),9,("AN",false))

end Zodiac.Local
