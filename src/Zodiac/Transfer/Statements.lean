import Zodiac.Survivor.Counts
import Zodiac.Interior.Predecessor

namespace Zodiac.Transfer

open Rotation Overlap
open Inverse (atPos)
open Forward (Near fill change clean edits)

set_option maxRecDepth 32768
set_option maxHeartbeats 120000000
set_option synthInstance.maxSize 4096

abbrev Slot := Nat × Nat
abbrev Record := Word × List (Char × Char)

def slots : List Slot := [(0,20),(1,20),(1,21),(1,22),(2,20),(2,21),(2,22),(2,23),(2,24)]

def unpack : Word → List (Char × Char)
  | a::b::v => (a,b)::unpack v
  | _ => []

def catalogue : List Record :=
  (((include_str "../../../research/results/runs/transfer/certificate.tsv").toList.splitOn '\n').drop 1).filterMap
    fun w => match w.splitOn '\t' with
    | [a,b] => some (a,unpack b)
    | _ => none

def slot (u : Word) : Slot := (u.idxOf '9',31 - u.reverse.idxOf 'C')

def region (p : Slot) := catalogue.filter fun g => slot g.1 == p

def sites (p : Slot) (u : Word) :=
  u.length = 32 ∧ atPos u 5 = 'O' ∧ atPos u 13 = 'O' ∧
  atPos u p.1 = '9' ∧ atPos u 31 = '9' ∧ atPos u (p.1+1) = 'C' ∧ atPos u p.2 = 'C'

def agrees (p : Slot) (v : Word) :=
  v.length = 32 ∧ atPos v 5 = atPos v 13 ∧ atPos v p.1 = atPos v 31 ∧
    atPos v (p.1+1) = atPos v p.2

def Exact : Prop :=
  ∀ i j : Nat, i < j → j < 34 → ∀ w, Whole.phrase w →
    ∀ k : Key Char, (Flips.projected i j).map k ≠ w

def survives (i j : Nat) (w x : Word) (k : Key Char) :=
  let u := Flips.projected i j
  Whole.phrase w ∧ Near w (u.map k) ∧ joint x u k

def Classification : Prop :=
  ∀ i j : Nat, i < j → j < 34 → ∀ w, ∀ x ∈ Survivor.readings, ∀ k : Key Char,
    survives i j w x k ↔ j < 4 ∧ w = Survivor.phrase ∧
    Survivor.tape.map k = Survivor.literal ∧ joint x Survivor.tape k

def Complete : Prop :=
  ∀ i j : Nat, i < j → j < 34 → ∀ w, ∀ x ∈ Survivor.readings, ∀ k : Key Char,
    Runs.alphabetic k ∧ survives i j w x k ↔ j < 4 ∧ w = Survivor.phrase ∧
    Survivor.domain (Survivor.read k) ∧ Survivor.pins k (Survivor.read k)

end Zodiac.Transfer
