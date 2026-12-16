import Zodiac.Whole.Alignment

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

def pair (w : Word) (i j : Nat) := atPos w i == atPos w j

def shorter (w : Word) :=
  (pair w 0 24 && pair w 1 30) ||
  ((pair w 0 30 || pair w 0 24) && pair w 4 12) ||
  ((pair w 0 25 || pair w 1 30) && pair w 5 13)

def equal (w : Word) :=
  (pair w 0 25 && pair w 1 31) ||
  ((pair w 0 25 || pair w 1 31 || (pair w 1 25 && pair w 0 31)) && pair w 5 13)

def longer (w : Word) :=
  ((pair w 1 26 || pair w 0 26) && pair w 2 32 && pair w 6 14) ||
  (pair w 0 26 && pair w 1 32 && (pair w 6 14 || pair w 5 14 || pair w 5 13)) ||
  (pair w 0 25 && (pair w 1 32 || pair w 1 31) && pair w 5 13)

def possible (w : Word) (n : Nat) :=
  if n == 31 then shorter w else if n == 32 then equal w else n == 33 && longer w

theorem applies (h : copiesAgree y) : meets y := by
  exact ⟨h.2 (0,25) (by decide +kernel),h.2 (1,31) (by decide +kernel),h.2 (5,13) (by decide +kernel)⟩

end Zodiac.Whole
