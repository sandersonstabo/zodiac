import Zodiac.Statements

namespace Zodiac.Lapses

abbrev Mask := Fin 256
abbrev Schedule := Char → List Char

def chosen (m : Mask) (i : Nat) := m.val.testBit i

def eligible (m : Mask) : Bool :=
  chosen m 0 && chosen m 1 && !chosen m 2 && chosen m 3 && chosen m 5 &&
    (!chosen m 6 || chosen m 4 || chosen m 7)

def raw := symbols (include_str "../../../data/raw/z408.txt")
def literal := symbols (include_str "../../../data/solutions/z408.txt")
def table := (include_str "../../../data/solutions/z408-key.tsv").toList.splitOn '\n'

def key := table.filterMap fun row =>
  match row with
  | [c,'\t',l] => some (c,l)
  | _ => none

def pool (l : Char) := (key.filter fun x => x.2 == l).map Prod.fst

def sites : List (Nat × Char × Char) :=
  [(98,'A','S'),(108,'E','S'),(111,'A','I'),(147,'A','S'),
   (229,'A','S'),(233,'E','T'),(263,'C','S'),(265,'S','A')]

def letters := "ACEIST".toList

inductive Step
  | given (s : Char)
  | original (bit : Nat) (s : Char)
  | replacement (bit : Nat)
  deriving DecidableEq, Repr

def trace (l : Char) : List Step :=
  (((raw.zip literal).take 272).zipIdx 1).filterMap fun ((s,v),i) =>
    match sites.zipIdx.find? (fun e => e.1.1 == i) with
    | none => if v == l then some (.given s) else none
    | some ((_,_,w),bit) =>
        if v == l then some (.original bit s)
        else if w == l then some (.replacement bit)
        else none

def read (m : Mask) : Step → Option Char
  | .given s => some s
  | .original bit s => if chosen m bit then none else some s
  | .replacement bit => if chosen m bit then some ' ' else none

def lane (l : Char) (m : Mask) (i : Nat) : List Char :=
  (((trace l).filterMap (read m)).zipIdx).filterMap fun (s,n) =>
    if s != ' ' && n % (pool l).length == i then some s else none

def valid (c : Schedule) (l : Char) : Prop :=
  (c l).length = (pool l).length ∧ (c l).Nodup ∧ ∀ s ∈ c l, s ∈ pool l

def atSlot (c : Schedule) (l : Char) (i : Nat) := (c l).getD i ' '

def lost (xs : List Char) (s : Char) := xs.countP (· != s)

def measure (f : Char → Nat → Nat) : Nat :=
  (letters.map fun l => ((List.range (pool l).length).map (f l)).sum).sum

def cost (m : Mask) (c : Schedule) := measure fun l i => lost (lane l m i) (atSlot c l i)

def Recognition : Prop :=
  (∀ m : Mask, ∀ c : Schedule, 4 ≤ cost m c) ∧
    (∀ m : Mask, (∃ c : Schedule, (∀ l ∈ letters, valid c l) ∧ cost m c = 4) ↔ eligible m = true) ∧
    ((List.finRange 256).filter eligible).length = 7

end Zodiac.Lapses
