import Zodiac.Inverse.Decode
import Zodiac.Clues.Exclusions

namespace Zodiac.Terms

open Rotation Runs Counting Window Inverse
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}

def position (y w : Word) (i : Nat) :=
  i+w.length ≤ 32 ∧ (y.drop i).take w.length = w

def apart (u v : Word) (r t : Nat) := r + u.length ≤ t ∨ t + v.length ≤ r

def place (pad extend : Bool) (u v : Word) (r t : Nat) :=
  apart u v r t ∧ ∃ x y, simultaneous pad extend x y ∧ position y u r ∧ position y v t

def nine : List (Nat × Nat) :=
  [(14,3),(15,3),(16,3),(17,3),(17,11),(18,3),(18,11),(19,3),(19,11)]

def swaps (w : Word) : List Word :=
  match w with
  | a :: b :: tail => (b :: a :: tail) :: (swaps (b :: tail)).map (List.cons a)
  | _ => []

def changes (u v : Word) :=
  u = angle ∧ v ∈ swaps distance ∨ u ∈ swaps angle ∧ v = distance

def extra := "INCEHS".toList
def last := "INCHSE".toList
def allowedSwap (extend : Bool) (u v : Word) (r t : Nat) :=
  u = angle ∧ (v = last ∧ r = 14 ∧ t = 21 ∨
    extend = false ∧ v = extra ∧ 14 ≤ r ∧ r ≤ 19 ∧ t = 26)

def Exact : Prop :=
  ∀ pad extend r t, place pad extend angle distance r t ↔ (r,t) ∈ nine

def Repeated : Prop :=
  ∀ pad extend x y r t, simultaneous pad extend x y → apart angle distance r t →
    position y angle r → position y distance t →
    atPos y 5 = 'C' ∧ atPos y 13 = 'C' ∧
    (t = 3 → atPos x 0 = 'S' ∧ atPos x 9 = 'E') ∧ (r = 19 → atPos x 0 = 'S')

def ForwardSwap : Prop :=
  ∀ pad extend u v r t, changes u v → r < t →
    (place pad extend u v r t ↔ allowedSwap extend u v r t)

def Since : Prop :=
  ∀ pad x y, simultaneous pad false x y → position y extra 26 →
    (x.take 5 = "SINCE".toList ↔ y.take 2 = "SS".toList)

end Zodiac.Terms
