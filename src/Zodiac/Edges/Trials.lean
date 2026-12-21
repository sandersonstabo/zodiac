import Zodiac.Edges.Places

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

structure Trial where
  reading : Reading
  step : Option (Action × Nat)
  deriving DecidableEq

def edits (m : Reading) (a : Action) : List Trial :=
  (List.range (bound a 32)).map fun i => ⟨m,some (a,i)⟩

def trials (m : Reading) : List Trial :=
  ⟨m,none⟩ :: match m with
    | .spelling => []
    | .reduced => edits m .drop
    | _ => edits m .replace ++ edits m .swap

def pool := choices.flatMap trials

def symbol (t : Trial) : Nat → Char :=
  match t.step with
  | none => atPos (word t.reading)
  | some (a,i) => sample (word t.reading) a i

def pair (i j : Nat) (t : Trial) := either (symbol t i) (symbol t j)

def compatible (p : Sites) (t : Trial) :=
  pair p.nine p.last t = true ∧ pair p.firstC p.secondC t = true ∧ pair p.firstO p.secondO t = true

def applyStep (u : Word) (t : Trial) :=
  match t.step with
  | none => u
  | some (a,i) => repair u a i

def accepts (u : Word) (m : Reading) (t : Trial) (b : Char) (v : Word) :=
  t.reading = m ∧ v = fill (applyStep u t) b

def sum : List Nat → Nat
  | [] => 0
  | n::ns => 2^n ||| sum ns

def code (i j : Nat) :=
  sum ((pool.zipIdx.filter fun z => pair i j z.1).map Prod.snd)

def selected (ts : List Trial) := sum (ts.map pool.idxOf)

theorem setBit (ns : List Nat) (i : Nat) : (sum ns).testBit i = true ↔ i ∈ ns := by
  induction ns with
  | nil => simp [sum]
  | cons n ns ih =>
    simp only [sum,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,ih,List.mem_cons]
    rw [eq_comm (a:=n)]

theorem marked {t : Trial} (h : t ∈ pool) (p : pair i j t = true) :
    (code i j).testBit (pool.idxOf t) = true := by
  have l := List.idxOf_lt_length_iff.mpr h
  apply (setBit _ _).mpr
  refine List.mem_map.mpr ⟨(t,pool.idxOf t),List.mem_filter.mpr ⟨?_,p⟩,rfl⟩
  exact List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨l,List.getElem_idxOf l⟩)

theorem recover {t : Trial} {ts : List Trial} (h : t ∈ pool)
    (b : (selected ts).testBit (pool.idxOf t) = true) : t ∈ ts := by
  obtain ⟨q,k,r⟩ := List.mem_map.mp ((setBit _ _).mp b)
  have l := List.idxOf_lt_length_iff.mpr h
  have s : pool.idxOf q < pool.length := r ▸ l
  have a := List.getElem_idxOf s
  simp only [r,List.getElem_idxOf l] at a
  exact a.symm ▸ k

def consistent (p : Sites) :=
  code p.nine p.last &&& code p.firstC p.secondC &&& code p.firstO p.secondO

theorem encoded {t : Trial} {p : Sites} (h : t ∈ pool) (c : compatible p t) :
    (consistent p).testBit (pool.idxOf t) = true := by
  simp only [consistent,Nat.testBit_and,marked h c.1,marked h c.2.1,marked h c.2.2,Bool.and_self]

end Zodiac.Edges
