import Zodiac.Whole.Statements

namespace Zodiac.Whole

open Rotation Window Inverse
open Forward (Near)
open Grammar (Expr)
open Local (menu joins text headText)

set_option maxRecDepth 32768
set_option maxHeartbeats 98000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {d link : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {q p : Expr} {s : String}

def reading (y : Word) := copiesAgree y ∧ ∃ w, phrase w ∧ Near w y

def TotalSources : Prop :=
  ∃ a : List Word, a.length = 98 ∧ a.Nodup ∧ ∀ w, w ∈ a ↔ phrase w ∧ appears w

def TotalReadings : Prop :=
  ∃ b : List Word, b.length = 118 ∧ b.Nodup ∧ ∀ y, y ∈ b ↔ reading y

def Initial : Prop :=
  ∀ w, phrase w → ∀ a : Char, copiesAgree (a::w) → atPos w 0 = 'S' ∧ atPos w 4 = 'N'

end Zodiac.Whole
