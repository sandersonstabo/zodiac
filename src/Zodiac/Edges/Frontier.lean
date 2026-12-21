import Zodiac.Edges.Trials

namespace Zodiac.Edges

open Rotation Overlap Transfer Correction
open Inverse (atPos)
open LastRow (orient)
open Forward (Near fill change clean)
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000
set_option synthInstance.maxSize 4096

variable {w u v t x y z : Word} {a b c : Char} {k : Key Char} {i j n : Nat}
variable {e : Outer} {f : Inner} {g : Cuts} {m : Reading} {r : Action} {s : Char}

def modified (m : Reading) (a : Action) (i : Nat) : Trial := ⟨m,some (a,i)⟩

def classic (p : Sites) : List Trial :=
  if p.nine == 0 && p.last == 31 && p.firstC == 1 && p.secondC == 20 then
    [modified .plus .replace p.firstO, modified .plus .replace p.secondO,
     modified .four .replace p.firstO, modified .four .replace p.secondO,
     modified .reduced .drop p.firstO, modified .reduced .drop p.secondO] ++
      (if p.firstO == 5 && p.secondO == 13 then [⟨.spelling,none⟩] else [])
  else []

def residual (p : Sites) : List Trial :=
  match p.nine, p.last, p.firstC, p.secondC, p.firstO, p.secondO with
  | 1,31,0,20,4,11 => [modified .plus .swap 0]
  | 1,31,0,20,4,12 => [modified .four .swap 0]
  | 1,31,0,_,5,12 => [modified .reduced .drop 0]
  | 1,31,2,20,5,12 => [modified .reduced .drop 0, modified .reduced .drop 1]
  | 1,27,2,20,5,12 => [modified .reduced .drop 1]
  | 0,31,1,c,2,13 => [modified .ninety .replace 1,modified .ninety .replace c]
  | 2,31,3,20,4,10 => [modified .ninety .swap 3]
  | 2,31,3,21,a,b =>
    [modified .ninety .replace a, modified .ninety .replace b] ++
      (if a == 6 && b == 13 then [modified .ninety .swap 6] else [])
  | _,_,_,_,_,_ => []

def frontier (p : Sites) := classic p ++ residual p

def tested (p : Sites) : Bool :=
  let hit := consistent p
  hit &&& selected (frontier p) == hit

theorem listed {t : Trial} {p : Sites} (h : t ∈ pool) (c : compatible p t)
    (s : tested p = true) : t ∈ frontier p := by
  have e : consistent p &&& selected (frontier p) = consistent p := eq_of_beq s
  apply recover h
  have l := congrArg (fun z : Nat => z.testBit (pool.idxOf t)) e
  simpa only [Nat.testBit_and,encoded h c,Bool.true_and] using l

end Zodiac.Edges
