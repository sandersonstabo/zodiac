import Zodiac.Covering.Statements

namespace Zodiac.Sites

open Rotation Clues Covering Multiplicity

inductive Edit
  | replace
  | omit
  deriving DecidableEq

def mark (op : Edit) (w : Word) (site : Nat) :=
  match op with
  | .replace => w.set site '.'
  | .omit => w.eraseIdx site

def pair (op : Edit) (site : Nat) : Word × Word :=
  if site < 7 then (mark op "RADIANS".toList site, "INCHES".toList)
  else ("RADIANS".toList, mark op "INCHES".toList (site-7))

def positions (x y : Nat) : List Spot :=
  (List.range (z32.length + 1 - x)).flatMap fun r =>
    ((List.range (z32.length + 1 - y)).filter fun i =>
      r + x ≤ i || i + y ≤ r).map fun i => (r+1,i+1)

def places (op : Edit) (site : Nat) :=
  positions (pair op site).1.length (pair op site).2.length

def demands (op : Edit) (site : Nat) (p : Spot) : Mask :=
  let (a,b) := pair op site
  (((z32.drop (p.1-1)).zip a) ++ ((z32.drop (p.2-1)).zip b)).filter (fun q => q.2 != '.')

def Admits (k : Key Char) (op : Edit) (site : Nat) :=
  ∃ p ∈ places op site, ∃ j : Key Char, z13.map j = z13.map k ∧ Matches j (demands op site p) ∧
    Cycling j ∧ Upper j (z13 ++ z32)

def Required (k : Key Char) (op : Edit) (site : Nat) :=
  Admits k op site ∧ (¬∃ p ∈ spots, Works k p) ∧
    ∀ other < 13, Admits k op other → other = site

def Necessary : Prop :=
  ∀ k : Key Char, ∀ op : Edit, Required k op 11 → 'E' ∈ "AN0M".toList.map k

def Full : Prop :=
  ∀ op : Edit, ∀ site < 13,
    (places op site).length = (if op = .replace then 420 else 462) ∧
    (places op site).Nodup ∧
    ∀ p : Spot, p ∈ places op site ↔
      1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + (pair op site).1.length ≤ z32.length + 1 ∧
        p.2 + (pair op site).2.length ≤ z32.length + 1 ∧
        (p.1 + (pair op site).1.length ≤ p.2 ∨ p.2 + (pair op site).2.length ≤ p.1)

end Zodiac.Sites
