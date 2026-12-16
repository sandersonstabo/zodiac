import Zodiac.Window.Label

namespace Zodiac.Inverse

open Rotation Runs Counting Window

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {a : Char} {i j n : Nat}

def steps (v : Word) (n : Nat) :=
  ∀ i j, ∀ hi : i < v.length, ∀ hj : j < v.length,
    i < j → v[i] = v[j] → i+n = j

def sparse (v : Word) :=
  ∀ i j r, ∀ hi : i < v.length, ∀ hj : j < v.length, ∀ hr : r < v.length,
    i < j → j < r → v[i] = v[j] → v[j] = v[r] → False

def walking (u v : Word) (n : Nat) :=
  ∃ w : Word, w.Nodup ∧ w.length = n ∧ Fragment w u ∧ Fragment w v

def GapTheorem : Prop :=
  ∀ u v g : Word, ∀ n : Nat, u.length ≤ 1 → sparse v → n ≤ unseen.length →
    g.Nodup → (∀ c, c ∈ g ↔ c ∈ u ∨ c ∈ v) → (∀ c ∈ g, c ∉ unseen) →
    (walking u v n ↔ g.length ≤ n ∧ steps v n)

def pairs : List (Nat × Nat) := [(0,25),(1,31),(5,13)]
def atPos (y : Word) (i : Nat) := y.getD i ' '

def cycles (p : SizeProfile) (y : Word) :=
  ∀ d ∈ pairs, let a := atPos y d.1
              (y.take d.1).count a + p a = (y.take d.2).count a

def copiesAgree (y : Word) :=
  y.length = 32 ∧ ∀ d ∈ pairs, atPos y d.1 = atPos y d.2

def fromY (y : Word) (a : Char) : Key Char := fun c =>
  if c = 'N' then atPos y 27 else if c = '0' then atPos y 29 else
    if c = 'K' then a else atPos y (z32.idxOf c)

def distinctSigns := z32.eraseDups ++ "N0K".toList

def inferred (y : Word) (a : Char) : Word :=
  [atPos y 8, atPos y 26, atPos y 27, atPos y 28, atPos y 29, a,
    atPos y 29, atPos y 9, atPos y 29, atPos y 7, atPos y 27, atPos y 8, atPos y 9]

def signature (pad extend : Bool) (y : Word) (a : Char) :=
  copiesAgree y ∧ y ⊆ Partial.alphabet ∧ a ∈ Partial.alphabet ∧
  (signs.map (fromY y a)).Nodup ∧ atPos y 8 = atPos y 0 ∧ (extend = true → a = atPos y 30) ∧
  cycles (small pad) y ∧ cycles (large pad) y ∧
  ∀ b, (distinctSigns.map (fromY y a)).count b ≤ sharedSize pad b

def simultaneous (pad extend : Bool) (x y : Word) :=
  ∃ k, witness k extend x ∧ z32.map k = y ∧ fits k (small pad) ∧ fits k (large pad)

def Decode : Prop :=
  ∀ pad extend x y, simultaneous pad extend x y ↔ ∃ a, signature pad extend y a ∧ x = inferred y a

def Recovery : Prop :=
  ∀ pad extend x y, simultaneous pad extend x y →
    x = inferred y (if extend then atPos y 30 else atPos x 5)

end Zodiac.Inverse
