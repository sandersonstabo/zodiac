import Zodiac.Grammar.Classification

namespace Zodiac.Forward

open Rotation Runs Counting Window Inverse Terms
open Grammar (Expr choices term)

set_option maxRecDepth 8192
set_option maxHeartbeats 94000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend : Bool} {u v w x y z : Word} {i j n : Nat} {a b : Char}
variable {q p : Expr} {d : String}

inductive Near : Word → Word → Prop
  | done : Near [] []
  | keep {u v : Word} (c : Char) : Near u v → Near (c::u) (c::v)
  | replace (a b : Char) (w : Word) : Near (a::w) (b::w)
  | omit (a : Char) (w : Word) : Near (a::w) w
  | add (a : Char) (w : Word) : Near w (a::w)
  | reverse (a b : Char) (w : Word) : Near (a::b::w) (b::a::w)

def joins := ["AND","PLUS"]
def front (q : Expr) := term false q
def tail (d : String) (p : Expr) := d.toList ++ term true p

abbrev Case := Nat × Expr × String × Expr × Word

def occurs (pad extend : Bool) (i : Nat) (w : Word) :=
  ∃ x y, simultaneous pad extend x y ∧ Terms.position y w i

def admits (pad extend : Bool) (s : Case) :=
  let (i,q,d,p,w) := s
  q ∈ choices "A" ∧ d ∈ joins ∧ p ∈ choices "AN" ∧
  Near (front q ++ tail d p) w ∧ occurs pad extend i w

def options (pad : Bool) := if pad then "GJKMQVXZ".toList else "GMV".toList

def andText (b : Char) := "TWORADI".toList ++ [b] ++ "NSANDANINCH".toList
def andForm (b : Char) : Case := (6,("TWO",true),"AND",("AN",false),andText b)

def plusList : List (Nat × Expr) := [(15,"A",false),(11,"FIVE",true),(9,"TWELVE",true)]
def plusText (q : Expr) := front q ++ "PLUSONEINC".toList
def plusForm (t : Nat × Expr) : Case := (t.1,t.2,"PLUS",("ONE",false),plusText t.2)

def catalog (pad extend : Bool) :=
  (options pad).map andForm ++ if extend then [] else plusList.map plusForm

def Classification : Prop :=
  ∀ pad extend s, admits pad extend s ↔ s ∈ catalog pad extend

def Tight : Prop :=
  ∀ pad extend i q d p w, admits pad extend (i,q,d,p,w) → w ≠ front q ++ tail d p

def Count : Prop :=
  ∀ pad extend, (catalog pad extend).Nodup ∧
    (catalog pad extend).length = (if pad then 8 else 3) + if extend then 0 else 3

end Zodiac.Forward
