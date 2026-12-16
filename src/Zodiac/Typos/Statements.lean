import Zodiac.Precedence.Statements

namespace Zodiac.Typos

open Clues Turns Precedence

inductive Edit where
  | keep
  | replace (i : Nat)
  | insert (i : Nat)
  | erase (i : Nat)
  | swap (i : Nat)
deriving DecidableEq, Repr

open Edit

def edits (n : Nat) :=
  [keep] ++ (List.range n).map replace ++ (List.range (n+1)).map Edit.insert ++
  (List.range n).map erase ++ (List.range (n-1)).map swap

def act {α : Type} (v : List α) (a : α) : Edit → List α
  | keep => v
  | replace i => v.set i a
  | Edit.insert i => v.take i ++ a :: v.drop i
  | erase i => v.take i ++ v.drop (i+1)
  | swap i => v.take i ++ ((v.drop i).take 2).reverse ++ v.drop (i+2)

def source := "IAMNOTONLYMAN".toList

def script (k : Key Char) (e f : Edit) :=
  e ∈ edits source.length ∧ ∃ a b : Char,
  f ∈ edits (act source a e).length ∧ act (act source a e) b f = z13.map k

def near (k : Key Char) := ∃ e f, script k e f

def paths : List (Edit × Edit) :=
  [(replace 0,replace 8),(replace 8,replace 0),(replace 8,replace 11),
   (replace 11,replace 8),(swap 0,replace 8),(replace 8,swap 0)]

def flipped (k : Key Char) := Matches k (Anchors.span 'I' 'Y')

def Paths : Prop := ∀ k e f, script k e f → (e,f) ∈ paths

def Readings : Prop := ∀ k, near k ↔ Matches k (Only.form 'A') ∨ Matches k (Only.form 'I') ∨ flipped k

def Escape : Prop :=
  (∀ k a b r i, near k → complete k a b r i → flipped k) ∧
  ∃ k u v r i, near k ∧ complete k [u] [v] r i

def Price : Prop :=
  (∀ w a b r i, CoversAll w → near w.key → complete w.key a b r i → 5 ≤ both skips w) ∧
  ∃ w u v r i, CoversAll w ∧ near w.key ∧ complete w.key [u] [v] r i ∧ both skips w = 5

end Zodiac.Typos
