import Zodiac.Grammar.Classification

namespace Zodiac.Local

open Rotation Window Inverse
open Grammar (Expr Shape choices term fitting connects present)

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad d : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {p q : Expr} {m : Shape} {s : String}

def joins := ["AND","PLUS"]
def domain := "CGJKLMOQSVXZ".toList

def legal (y : Word) :=
  y.length = 32 ∧ atPos y 13 ∈ domain ∧ atPos y 25 ∈ domain ∧ atPos y 31 ∈ domain ∧
  atPos y 5 = atPos y 13 ∧
  (atPos y 13 ∈ ['L','S'] → atPos y 13 ∈ (y.drop 6).take 7) ∧ y.count 'A' ≤ 4

def cyclic (k : Key Char) (p : Runs.SizeProfile) :=
  ∀ a, ∃ w : Word, w.Nodup ∧ w.length = p a ∧ Fragment w (project k a z32)

def longOnly (pad : Bool) (y : Word) :=
  ∃ k, z32.map k = y ∧ y ⊆ Partial.alphabet ∧ cyclic k (small pad) ∧ cyclic k (large pad)

def Applies : Prop := ∀ pad y, longOnly pad y → legal y

def Restriction : Prop :=
  ∀ y, legal y → ∀ m s, fitting m → s ∈ joins → present m y → connects m y s →
    m = Grammar.singled ∧ s = "AND" ∧ Terms.position y "ONEINCHANDARADIAN".toList 8

def Alone : Prop :=
  ∀ pad m s, s ∈ joins →
    ((∃ y, longOnly pad y ∧ fitting m ∧ present m y ∧ connects m y s) ↔
      m = Grammar.singled ∧ s = "AND")

def menu (d : Bool) := if d then choices "AN" else choices "A"
def headText (d : Bool) (q : Expr) (s : String) := term d q ++ s.toList
def text (d : Bool) (q : Expr) (s : String) (p : Expr) := headText d q s ++ term (!d) p

abbrev Row := Nat × Expr × String × Expr

def entry (d : Bool) (r : Row) := text d r.2.1 r.2.2.1 r.2.2.2
def finalRow : Row := (8,("ONE",false),"AND",("A",false))

end Zodiac.Local
