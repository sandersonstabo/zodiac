import Zodiac.Correction.Block

namespace Zodiac.Correction

open Rotation Overlap Transfer
open Inverse (atPos)
open Forward (Near fill change clean edits)
open Local (menu joins text headText)
open Grammar (Expr)

set_option maxRecDepth 32768
set_option maxHeartbeats 120000000
set_option synthInstance.maxSize 4096

variable {w u v t x y z : Word} {a b c : Char} {k : Key Char} {i j n : Nat} {d : Bool}
variable {q r : Expr} {s : String} {p : Slot} {g : Record}
variable {act : Action} {b₀ : Char}

def forms : List Record :=
  (((include_str "../../../research/results/runs/transferred/certificate.tsv").toList.splitOn '\n').drop 1).filterMap
    fun w => match w.splitOn '\t' with
    | [a,b] => some (a,unpack b)
    | _ => none

def choices (p : Slot) := forms.filter fun g => slot g.1 == p

theorem contains : ∀ g ∈ catalogue, clean g.1 ∧ g.1 ∈ forms.map Prod.fst := by
  unfold clean; decide +kernel

def finalist (u w : Word) (a : Action) (i : Nat) :=
  (u = Survivor.tape ∧
    ((w = reduced ∧ a = .drop ∧ i = 13) ∨
    ((w = seventyTwo ∨ w = seventyFour) ∧ a = .replace ∧ (i = 5 ∨ i = 13)))) ∨
  (u ∈ alternatives ∧ w = ninety ∧ a = .replace ∧ i = 13)

instance (u w : Word) (a : Action) (i : Nat) : Decidable (finalist u w a i) := by
  unfold finalist; infer_instance

def approve (w : Word) (a : Action) (i : Nat) (g : Record) : Bool :=
  let v := repair g.1 a i
  g.2.any (clashes v w) || points v w || decide (finalist g.1 w a i)

def permitted (w : Word) (a : Action) (i : Nat) : Bool :=
  let f := sample w a i
  !lookup f || slots.all fun p =>
    !(aligned (stamp f) p) || (choices p).all (approve w a i)

def appears (w : Word) :=
  if w.length == 31 then (List.range 32).all (permitted w .drop)
  else if w.length == 33 then (List.range 33).all (permitted w .insert)
  else (List.range 32).all (permitted w .replace) && (List.range 31).all (permitted w .swap)

def screen (a b : Word) :=
  let n := a.length + b.length
  !(31 ≤ n && n ≤ 33 && coarse (a++b) n) || appears (a++b)

def block (d : Bool) (q : Expr) :=
  joins.all fun s => (menu (!d)).all fun r => screen (headText d q s) (Grammar.term (!d) r)

def Audited : Prop := ∀ d : Bool, ((menu d).all (block d)) = true

end Zodiac.Correction
