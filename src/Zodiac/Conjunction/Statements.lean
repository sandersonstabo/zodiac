import Zodiac.Forward.Classification
import Zodiac.Projection.Totals

namespace Zodiac.Conjunction

open Rotation Runs Counting Window Inverse Terms
open Projection (finalSign extras)
open Alternatives (partialKey visible contains records kept)

set_option maxRecDepth 8192
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char}

def menu (pad : Bool) := none :: (Forward.options pad).map some

def begins : Option Char → Nat
  | none => 8
  | some _ => 6

def target : Option Char → Word
  | none => "ONEINCHANDARADIAN".toList
  | some a => Forward.andText a

def short (pad extend : Bool) (form : Option Char) (x : Word) :=
  ∃ y, simultaneous pad extend x y ∧ position y (target form) (begins form)

def excluded : Option Char → Word
  | none => "ADCH".toList
  | some a => a :: "NCDH".toList

def common (pad : Bool) (form : Option Char) := (useBoth pad).filter (· ∉ excluded form)

def doubles : Option Char → Word
  | none => "EILNORST".toList
  | some _ => "EILORST".toList

def fixedLetters : Option Char → Key Char → Prop
  | none, k => k 'A' = 'O' ∧ k 'M' = 'N'
  | some _, k => k 'A' = 'O' ∧ k 'M' = 'R' ∧ k '[' = 'W'

def shape (pad extend : Bool) (form : Option Char) (v : Word) :=
  v.length = 8 ∧ v.Nodup ∧ v ⊆ common pad form ∧ v.take (leadingCount extend) ⊆ doubles form

def matchesKey (pad extend : Bool) (form : Option Char) (k : Key Char) :=
  shape pad extend form (signs.map k) ∧ fixedLetters form k

def allowed (pad extend : Bool) (form : Option Char) (x : Word) :=
  ∃ k, matchesKey pad extend form k ∧ z13.map k = x

def Criterion : Prop :=
  ∀ pad extend form, form ∈ menu pad → ∀ x,
    short pad extend form x ↔ allowed pad extend form x

def total (pad extend : Bool) : Option Char → Nat
  | none => if pad then (if extend then 489600 else 2203200) else (if extend then 158400 else 514800)
  | some _ => if pad then (if extend then 12600 else 67200) else (if extend then 5400 else 19800)

def Totals : Prop :=
  ∀ pad extend form, form ∈ menu pad →
    Size (short pad extend form) (total pad extend form)

def Separation : Prop :=
  ∀ pad extend x a, some a ∈ menu pad → short pad extend none x →
    ¬ short pad extend (some a) x

end Zodiac.Conjunction
