import Zodiac.Sections.Projection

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

def spare := "C9J|#kLPW".toList
def pool := "BEFGIJKLMOPQRSTVWXYZ".toList
def loop := "GJKLMOQSVXZ".toList
def left (s t u : Word) : Slots := [s,t,pool,pool,pool,['C'],pool,u]
def right (s t : Word) (a b : Char) : Slots := [s,[a],pool,[b],pool,pool,t]

def exactLeft := left loop loop "FS".toList
def excess := left ['O'] (loop.filter (· ∉ ['O','K'])) ['S']
def double := left ['O'] ['O'] ['S']
def withU := right ['G'] ['O'] 'U' 'W'
def withV := right ['G'] ['O'] 'V' 'R'
def block := "GOBLOCKS".toList
def alternate := "OOBLOCKS".toList
def mixed := ["GVERTOO","GVORESO","GVORETO","GVORISO","GVORITO","GVOREGO","GVORIGO"].map String.toList
def excludes (w : Word) := w.count 'O' != 3
def odd (w : Word) := excludes w || w == alternate || alternates.contains w
def counts (w : Word) := (w.count 'O' != 2 || mixed.contains w) &&
  (w.count 'O' != 3 || w == "GVORTOO".toList)

def checks (i : Nat) : Slots × (Word → Bool) :=
  match i with
  | 0 => (withU,fun _ => false)
  | 1 => (withV,counts)
  | 2 => (double,odd)
  | _ => (excess,excludes)

def check (i : Nat) (q : Slots) := consistent (checks i).1 (checks i).2 q
def tasks (i : Nat) := masks (checks i).1

end Zodiac.Sections
