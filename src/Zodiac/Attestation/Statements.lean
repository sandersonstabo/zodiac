import Zodiac.Ambiguity.Distribution

namespace Zodiac.Attestation

open Rotation Runs Window Inverse
open Conjunction (short matchesKey)
open Forward (Near edits clean)

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend two : Bool} {p q u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char} {ws : List Word}

def lexicon : List Word :=
  ((include_str "../../../data/vocabulary/early.txt").toList.splitOn '\n').filter (!·.isEmpty)

def little (w : Word) := decide (w.length ≤ 2)
def utterance (ws : List Word) := ws ⊆ lexicon ∧ (ws.filter little).length ≤ 1

def present (pad extend : Bool) (form : Option Char) (ws : List Word) (x : Word) :=
  short pad extend form x ∧ utterance ws ∧ Near x ws.flatten

def text (w : Word) := ["OUT".toList,"WERE".toList,w,"ON".toList]
def first := "OUTWERENEFTON".toList
def second := "OUTWERENESTON".toList
def answers : List (List Word × Word) :=
  [(text "LEFT".toList,first),(text "REST".toList,second),(text "WEST".toList,second)]

def Classification : Prop :=
  ∀ pad extend form, form ∈ Conjunction.menu pad → ∀ ws x,
    present pad extend form ws x ↔ form = none ∧ (ws,x) ∈ answers

def Readings : Prop :=
  ∀ pad extend form, form ∈ Conjunction.menu pad → ∀ x,
    (∃ ws, present pad extend form ws x) ↔ form = none ∧ (x = first ∨ x = second)

def Change : Prop :=
  ∀ pad extend form, form ∈ Conjunction.menu pad → ∀ ws x,
    present pad extend form ws x → x ≠ ws.flatten ∧
    ∃ c, c ∈ "LRW".toList ∧ x.set 7 c = ws.flatten ∧ atPos x 7 = 'N'

end Zodiac.Attestation
