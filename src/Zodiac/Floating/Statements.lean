import Zodiac.Inverse.Inventory

namespace Zodiac.Floating

open Rotation Runs Window Inverse

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {joint : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}

def headSigns (joint : Bool) := if joint then z13.eraseDups else []
def extra (joint : Bool) := if joint then "N0K".toList else []
def supply (joint : Bool) := z32.eraseDups ++ extra joint
def tailSigns := "ELzPW".toList
def outside := "C9J|#RTGX6FDVj%HELzPW".toList
def doubles := "C9O".toList

def coherent (joint : Bool) (k : Key Char) (a : Char) :=
  ∃ w : Word, w.Nodup ∧ Fragment w (project k a (headSigns joint)) ∧ Fragment w (project k a z32)

def viable (joint : Bool) (k : Key Char) (exempt : Word) :=
  ∀ a, a ∉ exempt → coherent joint k a

def conflict (joint : Bool) (k : Key Char) (a : Char) :=
  (a = k 'C' ∧ a ∈ tailSigns.map k) ∨ (a = k 'O' ∧ a ∈ outside.map k) ∨
  (a ∈ doubles.map k ∧ a ∈ (extra joint).map k)

def Criterion : Prop :=
  ∀ joint k, (joint = true → simple k) → ∀ a, coherent joint k a ↔ ¬ conflict joint k a

def Bound : Prop :=
  (∀ k, viable false k [k 'C',k 'O']) ∧
  (∀ k, simple k → viable true k [k 'C',k '9',k 'O'])

def Sharp : Prop :=
  ∀ joint, ∃ k, alphabetic k ∧ (joint = true → simple k) ∧
    ∀ e, viable joint k e → (if joint then 3 else 2) ≤ e.length

def amount (joint : Bool) (k : Key Char) (a : Char) := ((supply joint).map k).count a

def gaps (k : Key Char) (a : Char) (n : Nat) :=
  ∀ d ∈ pairs, atPos (z32.map k) d.1 = a → rank k a z32 d.1 + n = rank k a z32 d.2

end Zodiac.Floating
