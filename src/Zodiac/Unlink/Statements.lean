import Zodiac.Attestation.Statements

namespace Zodiac.Unlink

open Rotation Runs Window Inverse
open Conjunction (begins target)
open Attestation (utterance lexicon first second)
open Forward (Near edits clean)

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend two : Bool} {p q u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char} {ws vs ls rs : List Word}

def links (v : Word) (k : Key Char) :=
  ('C' ∈ v → k 'C' = k 'A') ∧ ('L' ∈ v → k 'L' = k 'N') ∧
  ('P' ∈ v → k 'P' = k '0') ∧ ('W' ∈ v → k 'W' = k 'K')

def free (v : Word) := 'P' ∉ v ∧ 'W' ∉ v

def pair (pad : Bool) (v : Word) (form : Option Char) (k : Key Char) :=
  alphabetic k ∧ simple k ∧ links v k ∧ fits k (small pad) ∧ fits k (large pad) ∧
    Terms.position (z32.map k) (target form) (begins form)

def reading (pad : Bool) (v : Word) (form : Option Char) (ws : List Word) (x : Word) :=
  (∃ k, pair pad v form k ∧ z13.map k = x) ∧ utterance ws ∧ Near x ws.flatten

def words (a : Char) := ["OVER".toList,[a,'U','N'],"USE".toList,"ON".toList]
def third := "OVERUFUNUSEON".toList
def fourth := "OVERUGUNUSEON".toList
def more : List (List Word × Word) := [(words 'F',third),(words 'G',fourth)]

def Classification : Prop :=
  ∀ pad v form, form ∈ Conjunction.menu pad → ∀ ws x, reading pad v form ws x ↔
    form = none ∧ ((ws,x) ∈ Attestation.answers ∨ (free v ∧ (ws,x) ∈ more))

def Only : Prop :=
  ∀ pad v form, form ∈ Conjunction.menu pad → ∀ x, (∃ ws, reading pad v form ws x) ↔
    form = none ∧ (x = Attestation.first ∨ x = second ∨ (free v ∧ (x = third ∨ x = fourth)))

def Error : Prop :=
  ∀ pad v form, form ∈ Conjunction.menu pad → ∀ ws x, reading pad v form ws x →
    x ≠ ws.flatten ∧
    ((atPos x 7 = 'N' ∧ ∃ c ∈ "LRW".toList, x.set 7 c = ws.flatten) ∨
      (free v ∧ atPos x 4 = 'U' ∧ x.eraseIdx 4 = ws.flatten))

end Zodiac.Unlink
