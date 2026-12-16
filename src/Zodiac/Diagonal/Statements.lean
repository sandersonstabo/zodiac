import Zodiac.Intervals.Comparison
import Zodiac.Reversal.Statements

namespace Zodiac.Diagonal

open Profiles Intervals Counting

def path (h w d n : Nat) :=
  ((List.range (h*w)).map fun i => i%h*w+i*d%w).filter fun j => j < n

def nine (d : Nat) := path 9 17 d 32
def two (d : Nat) := path 2 17 d 32
def turn (s : List Char) (p : Cells) := p.map fun i => s.getD i ' '

def interlace (d : Nat) :=
  ((List.range 17).flatMap fun i => [i,17+(i+d)%17]).filter fun j => j < 32

def width (p s : Cells) :=
  let v := s.map p.idxOf
  v.foldl max 0 + 1 - v.foldl min 32

def steps := (List.range 16).map Nat.succ

def short (p : Cells) (s : Cells) := decide (width p (expandSites s) ≤ 6)

def one (s : Cells) := short (nine 2) s

def allNine (s : Cells) := steps.any fun d => short (nine d) s

def either (s : Cells) := allNine s || steps.any fun d => short (two d) s

def split (s : Cells) := ((expandSites s).filter fun j => j < 17).length == 3

def compact (s : Cells) :=
  let v := expandSites s
  split s && decide (width (List.range 32) (v.filter (· < 17)) ≤ 3) &&
    decide (width (List.range 32) (v.filter (· ≥ 17)) ≤ 3)

def count (f : Cells → Bool) (n : Nat) := Size (fun s => panel s ∧ f s = true) n

def Route : Prop :=
  (path 9 17 2 153).map Nat.succ = Reversal.source.take 153 ∧
  path 9 17 2 13 = List.range 13 ∧ nine 2 = interlace 2 ∧
  (nine 2).Nodup ∧ (nine 2).length = 32 ∧
  ((turn z32 (nine 2)).drop 14).take 6 = "[EALMz".toList ∧ width (nine 2) actualSites = 6 ∧
  (∀ d ∈ steps, width (nine d) actualSites < 12 ↔ d = 2)

def Cluster : Prop :=
  Size panel 455 ∧ count one 4 ∧ count allNine 8 ∧ count either 19 ∧
  count split 135 ∧ count (fun s => split s && one s) 2 ∧
  count compact 4 ∧ count (fun s => compact s && one s) 2

def Singles : Prop := Size (fun s => eligible s ∧ width (nine 2) s ≤ 6) 48

def Native : Prop :=
  turn z13 (path 1 13 2 13) = "AN000NMEzKM[A".toList ∧
  ∀ k : Key Char,
    let s := (turn z13 (path 1 13 2 13)).map k
    (s[2]? = s[3]? ∧ s[3]? = s[4]?) ∧ ¬((s.drop 3).take 3 = "NOT".toList)

end Zodiac.Diagonal
