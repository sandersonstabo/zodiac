import Zodiac.Unlink.Endings
import Zodiac.Outside.Survival

namespace Zodiac.Sections

open Rotation Runs Window Inverse
open Conjunction (begins target)
open Attestation (utterance lexicon second)
open Outside (beginning ending exact relaxed)
open Unlink (pair joint third fourth links free)
open Forward (Near edits clean)

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend two : Bool} {p q u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char} {ws vs ls rs : List Word}

def survivor (pad : Bool) (v x y : Word) :=
  (∃ form ws, joint pad v form ws x y) ∧ Outside.sections y

def strict (w : Word) (edit : Bool) :=
  ∃ ws, utterance ws ∧ (if edit then Near w ws.flatten else w = ws.flatten)

def capped (pad : Bool) (v x y : Word) :=
  (∃ form ws, joint pad v form ws x y) ∧
    ((strict (beginning y) true ∧ strict (ending y) false) ∨
    (strict (beginning y) false ∧ strict (ending y) true))

def lefts := ["GOIETCES","GOIETCIS","GOIETCPS"].map String.toList
def alternates := ["OOOETCES","OOOETCIS","OOOETCPS"].map String.toList
def ends := ["OVERISO","OVERITO"].map String.toList
def otherEnds := "OVERIGO".toList :: ends
def across (x : Word) (ls rs : List Word) :=
  ls.flatMap fun l => rs.map fun r => (x, l ++ target none ++ r)

def observed := across third lefts ["GVORTOO".toList] ++ across third alternates otherEnds ++
  across fourth alternates ends

def Eighteen : Prop :=
  ∀ x y, survivor false [] x y ↔ (x,y) ∈ observed

def Size : Prop := observed.Nodup ∧ observed.length = 18

def Tokens : Prop := ∀ v x y, ¬ capped false v x y

def Returned : Prop :=
  ∀ pad v x y, survivor pad v x y → (x = Attestation.first ∨ x = second) →
    pad = true ∧ 'W' ∉ v ∧ ending y = "OUTWEEK".toList ∧ (ending y).take 5 = x.take 5

end Zodiac.Sections
