import Zodiac.Local.Cycles
import Zodiac.Reversal.Statements

namespace Zodiac.Controls

open Rotation Runs Window

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}

inductive Code where
  | first
  | second
  | printed
deriving DecidableEq

def raw := symbols (include_str "../../../data/raw/z340.txt")

def signs : Code → Word
  | .first => (symbols (include_str "../../../data/raw/z408.txt")).take 390
  | .second => Reversal.source.map fun i => raw.getD (i-1) ' '
  | .printed => raw

def decode (d : Code) : Key Char :=
  let table := if d == .first then Lapses.key else Capacities.later
  fun s => (table.lookup s).getD ' '

def letters (s : String) := s.toList.filter (fun c => 'A' ≤ c && c ≤ 'Z')

def plainA := (letters (include_str "../../../data/solutions/z408.txt")).take 390
def plainB := letters (include_str "../../../data/solutions/z340.txt")

def Consistency : Prop :=
  (signs .first).length = 390 ∧ (signs .second).length = 340 ∧ raw.length = 340 ∧
  (signs .first).map (decode .first) = plainA ∧ (signs .second).map (decode .second) = plainB ∧
  (raw.map (decode .printed)) ⊆ Partial.alphabet

def matchesShape (v : Word) :=
  v.length == 32 && v.eraseDups.length == 29 && v.all (fun c => v.count c ≤ 2)

def window (d : Code) (i : Nat) := ((signs d).drop i).take 32

def candidates (d : Code) := (List.range ((signs d).length - 31)).filter fun i => matchesShape (window d i)

def blocked (f : Key Char) (v : Word) :=
  v.any fun c => decide (1 < v.count c) && !(Local.domain.contains (f c))

def cyclesOf (f : Key Char) (v : Word) (p : SizeProfile) :=
  ∀ a, ∃ w : Word, w.Nodup ∧ w.length = p a ∧ Fragment w (project f a v)

def Rejection : Prop :=
  ∀ (d : Code) (i : Nat), i+32 ≤ (signs d).length → matchesShape (window d i) = true →
    ∀ k, (window d i).map k = (window d i).map (decode d) →
      ∀ pad, ¬ (cyclesOf k (window d i) (small pad) ∧ cyclesOf k (window d i) (large pad))

def Coverage : Prop := (candidates .first).length = 29 ∧
  (candidates .second).length = 8 ∧ (candidates .printed).length = 23

end Zodiac.Controls
