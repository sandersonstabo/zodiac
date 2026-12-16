import Zodiac.Exchanges.Classification

namespace Zodiac.Grammar

open Rotation Runs Counting Window Inverse Terms

set_option maxRecDepth 8192
set_option maxHeartbeats 44000000
set_option synthInstance.maxSize 2048

variable {k l : Key Char} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}

abbrev Expr := String × Bool
abbrev Shape := Nat × Expr × Nat × Expr
abbrev Case := Shape × Option String

def digits := Numbers.names.take 10
def tens := (Numbers.names.drop 20).take 8
def units := digits.drop 1
def integers :=
  (Numbers.names.take 20).filter (· != "ONE") ++
  tens.flatMap (fun n => n :: units.map (n ++ ·)) ++ ["ONEHUNDRED"]

def below (article : String) : List String :=
  ["HALF","AHALF","ONEHALF","HALF" ++ article,"AQUARTER","ONEQUARTER",
    "AQUARTEROF" ++ article,"THREEQUARTERSOF" ++ article]

def mixed := units.flatMap fun n => [n ++ "ANDAHALF",n ++ "ANDAQUARTER"]
def decimals := digits.map ("POINT" ++ ·)

def choices (article : String) :=
  ("ONE" :: article :: below article).map (·,false) ++ (integers ++ mixed ++ decimals).map (·,true)

def links := ["","AND","PLUS","BY","AT","THEN","WITH","ON","OF","ALONG","IN","FROM","TO","FOR","OR"]

def term (d : Bool) (q : Expr) : Word :=
  q.1.toList ++ (if d then "INCH" else "RADIAN").toList ++
    (if q.2 then (if d then "ES" else "S").toList else [])

def first (m : Shape) := term false m.2.1
def second (m : Shape) := term true m.2.2.2
def endA (m : Shape) := m.1 + (first m).length
def endB (m : Shape) := m.2.2.1 + (second m).length

def fitting (m : Shape) :=
  m.2.1 ∈ choices "A" ∧ m.2.2.2 ∈ choices "AN" ∧
  apart (first m) (second m) m.1 m.2.2.1

def present (m : Shape) (y : Word) :=
  Terms.position y (first m) m.1 ∧ Terms.position y (second m) m.2.2.1

def connects (m : Shape) (y : Word) (s : String) :=
  s ∈ links ∧
    ((endA m + s.length = m.2.2.1 ∧ Terms.position y s.toList (endA m)) ∨
     (endB m + s.length = m.1 ∧ Terms.position y s.toList (endB m)))

def linkage (m : Shape) (y : Word) (s : Option String) :=
  match s with
  | none => endA m ≠ m.2.2.1 ∧ endB m ≠ m.1
  | some text => connects m y text

def fitsWords (pad extend : Bool) (m : Shape) (x y : Word) :=
  simultaneous pad extend x y ∧ fitting m ∧ present m y

def found (pad extend : Bool) (c : Case) :=
  ∃ x y, fitsWords pad extend c.1 x y ∧ linkage c.1 y c.2

def base : List Case := [
  ((15,("ONE",false),8,("ONE",false)),some ""),
  ((15,("ONE",false),9,("AN",false)),some ""),
  ((16,("ONE",false),8,("ONE",false)),none),
  ((16,("ONE",false),9,("AN",false)),none),
  ((15,("A",false),8,("ONE",false)),some ""),
  ((15,("A",false),9,("AN",false)),some ""),
  ((16,("A",false),8,("ONE",false)),none),
  ((16,("A",false),9,("AN",false)),none),
  ((17,("A",false),8,("ONE",false)),none),
  ((17,("A",false),8,("ONE",false)),some "BY"),
  ((17,("A",false),8,("ONE",false)),some "AT"),
  ((17,("A",false),8,("ONE",false)),some "ON"),
  ((17,("A",false),8,("ONE",false)),some "OF"),
  ((17,("A",false),8,("ONE",false)),some "IN"),
  ((17,("A",false),8,("ONE",false)),some "TO"),
  ((17,("A",false),8,("ONE",false)),some "OR"),
  ((17,("A",false),9,("AN",false)),none),
  ((17,("A",false),9,("AN",false)),some "BY"),
  ((17,("A",false),9,("AN",false)),some "ON"),
  ((17,("A",false),9,("AN",false)),some "OF"),
  ((17,("A",false),9,("AN",false)),some "IN"),
  ((17,("A",false),9,("AN",false)),some "TO"),
  ((17,("A",false),9,("AN",false)),some "OR"),
  ((17,("A",false),7,("FOUR",true)),some ""),
  ((18,("A",false),8,("ONE",false)),none),
  ((18,("A",false),8,("ONE",false)),some "AND"),
  ((18,("A",false),8,("ONE",false)),some "FOR"),
  ((18,("A",false),9,("AN",false)),none),
  ((18,("A",false),9,("AN",false)),some "FOR"),
  ((18,("A",false),7,("FOUR",true)),none),
  ((15,("TWO",true),8,("ONE",false)),some ""),
  ((15,("TWO",true),9,("AN",false)),some ""),
  ((16,("TWO",true),9,("AN",false)),none),
  ((15,("FOUR",true),9,("AN",false)),some ""),
  ((15,("FIVE",true),9,("AN",false)),some ""),
  ((15,("TEN",true),8,("ONE",false)),some ""),
  ((15,("TEN",true),9,("AN",false)),some ""),
  ((16,("TEN",true),9,("AN",false)),none)]

def extra : List Case := [
  ((17,("A",false),8,("SIX",true)),some ""),
  ((18,("A",false),8,("SIX",true)),none),
  ((15,("ZERO",true),9,("AN",false)),some ""),
  ((15,("SIX",true),8,("ONE",false)),some ""),
  ((15,("SIX",true),9,("AN",false)),some ""),
  ((16,("SIX",true),9,("AN",false)),none)]

def results (pad : Bool) := if pad then base ++ extra else base

def Alignment : Prop :=
  ∀ pad extend m x y, fitsWords pad extend m x y →
    m.2.2.1 + m.2.2.2.1.length = 11 ∧ endB m ≤ m.1 ∧
    Terms.position y "INCH".toList 11 ∧ atPos y 5 = 'C'

def Classification : Prop :=
  ∀ pad extend c, found pad extend c ↔ c ∈ results pad

def singled : Shape := (18,("A",false),8,("ONE",false))

def Conjunction : Prop :=
  ∀ pad extend m s, s ∈ ["AND","PLUS"] →
    (found pad extend (m,some s) ↔ m = singled ∧ s = "AND")

def Sizes : Prop :=
  ∀ pad, let cases := results pad
         let forms := (cases.map Prod.fst).eraseDups
         cases.Nodup ∧ cases.length = (if pad then 44 else 38) ∧
         forms.length = (if pad then 28 else 22) ∧
         (forms.filter (fun s => !s.2.1.2 && !s.2.2.2.2)).length = 12

end Zodiac.Grammar
