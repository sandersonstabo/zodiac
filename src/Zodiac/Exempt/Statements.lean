import Zodiac.Connected.Statements

namespace Zodiac.Exempt

structure Links where
  left : Bool
  circle : Bool
  last : Bool
  deriving DecidableEq

end Zodiac.Exempt

namespace Zodiac.Exempt

open Rotation Runs Window Inverse
open Whole (reading)
open Connected (rotates)

set_option maxRecDepth 32768
set_option maxHeartbeats 96000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {l : Links} {u v w x y z e : Word} {i j n : Nat} {a b c : Char}

def accepts (l : Links) (y : Word) (k : Key Char) :=
  z32.map k = y ∧ (l.left → k 'N' = k 'L') ∧
  (l.circle → k '0' = k 'P') ∧ (l.last → k 'K' = k 'W')

def permitted (k : Key Char) (e : Word) := ∀ a, a ∉ e → rotates k a

def rules : List Word := [
  "#M", "9A", "9M", "9O", "A8", "AD", "AG", "AR", "AT", "AV",
  "Aj", "CL", "CM", "CO", "CW", "JM", "JO", "J[z", "M%", "M6",
  "M?", "ME", "MF", "MG", "MH", "MV", "Mj", "Mz", "O%", "O6",
  "OA", "OD", "OE", "OF", "OG", "OH", "OL", "OR", "OT", "OV",
  "OW", "OX", "kA", "k[E", "|A", "|M"].map String.toList

def value (y : Word) (c : Char) := atPos y (z32.idxOf c)

def selected (y r : Word) :=
  match r with
  | [] => none
  | a::t => if t.all (fun c => value y c == value y a) then some (value y a) else none

def base (y : Word) := (rules.filterMap (selected y)).eraseDups

def additional (l : Links) (y : Word) :=
  (if l.left then [value y 'L'] else []) ++ (if l.circle then [value y 'P'] else [])

def minimum (l : Links) (y : Word) := (base y ++ additional l y).eraseDups

def model (l : Links) (y : Word) : Key Char
  | 'N' => if l.left then value y 'L' else 'B'
  | '0' => if l.circle then value y 'P' else 'J'
  | 'K' => if l.last then value y 'W' else 'K'
  | c => value y c

def Classification : Prop :=
  ∀ y, reading y → ∀ l e,
    ((∃ k, accepts l y k ∧ permitted k e) ↔ minimum l y ⊆ e)

def Distinct : Prop :=
  ∀ y, reading y → ∀ l e,
    ((∃ k, accepts l y k ∧ simple k ∧ permitted k e) ↔
      simple (model l y) ∧ minimum l y ⊆ e)

def Lower : Prop :=
  ∀ y, reading y → ∀ l, l.circle = true → 2 ≤ (minimum l y).length

end Zodiac.Exempt
