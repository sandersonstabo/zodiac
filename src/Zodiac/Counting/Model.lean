import Zodiac.Counting.Enumerate
import Zodiac.Completion.Restricted
import Zodiac.Alternation.Equivalence

namespace Zodiac.Counting

open Rotation Misprint Completion Alternation

abbrev Extra := List Site

def upper := "ABCDEFGHIJKLMNOPQRSTUVWXYZ".toList

def reduced := "ABCDEGHIJKLNOPQRSTUVWXYZ".toList

def printed (p : Placement) := long.map (clean p)

def anchors (p : Placement) : List Mark :=
  [('A','A'),('M','N'),('[','U'),('z','R')] ++ (if p.2 = 23 then [] else [('E','L')])

def doubles (p : Placement) : Word := if p.2 = 2 then ['C','9'] else ['C','9','O']

def exclude (p : Placement) : Word := if p.2 = 23 then ['D','L'] else ['D']

def link (a : Char) (cs : Word) := cs.map fun c => (a,c)

def edges (p : Placement) : List Mark :=
  link 'C' (if p.2 = 23 then "0LzPW" else "ELzPW").toList ++
    if p.2 = 2 then []
    else link 'O' (if p.2 = 11 then "C9J|#0TGX6FDVj%HELzPW"
      else if p.2 = 12 then "C9J|#R0GX6FDVj%HELzPW"
      else "C9J|#RTGX6FDVj%H0LzPW").toList

def board (p : Placement) (e : Extra) : Board where
  text := printed p
  pinned := anchors p ++ (words p ++ e).map (fun t => (clean p t.1,t.2))
  repeaters := doubles p
  edges := edges p
  forbidden := exclude p

def Supply (g : Key Char) (p : Placement) (e : Extra) :=
  ∀ t ∈ e, g (clean p t.1) = t.2

def Standard (p : Placement) (e : Extra) (alphabet : Word) (g : Key Char) :=
  Test p g ∧ Supply g p e ∧ ∀ a ∈ printed p, g a ∈ alphabet

def Basis (p : Placement) (e : Extra) (alphabet : Word) :=
  Draw (printed p) (Standard p e alphabet)

def Local (p : Placement) (e : Extra) :=
  Draw (printed p) (fun g => Standard p e upper g ∧ Stock p g)

def addPhrase := Misprint.write 19 "YOUAND".toList

def Count (p : Placement) (e : Extra) (alphabet : Word) := (board p e).count alphabet

def Limited (p : Placement) (e : Extra) :=
  if Reserve p then Count p e upper else Count p e upper - Count p e reduced

end Zodiac.Counting
