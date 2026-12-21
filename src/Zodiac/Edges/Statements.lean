import Zodiac.Correction.Geometry

namespace Zodiac.Edges

open Rotation Overlap Transfer Correction
open Inverse (atPos)
open LastRow (orient)
open Forward (Near fill change clean)
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000
set_option synthInstance.maxSize 4096

structure Outer where
  life : Bool
  will : Bool
  easy : Bool
  paradice : Bool
  death : Bool
  deriving DecidableEq

structure Inner where
  be : Bool
  an : Bool
  one : Bool
  inWord : Bool
  deriving DecidableEq

inductive Reading where
  | plus
  | four
  | reduced
  | ninety
  | spelling
  deriving DecidableEq

def word : Reading → Word
  | .plus => seventyTwo
  | .four => seventyFour
  | .reduced => Correction.reduced
  | .ninety => Correction.ninety
  | .spelling => Survivor.literal

abbrev Cuts := Nat × Nat

structure Parts where
  life : Word
  will : Word
  be : Word
  an : Word
  easy : Word
  one : Word
  inWord : Word
  paradice : Word
  death : Word
  deriving DecidableEq

def assemble (e : Outer) (f : Inner) (p : Parts) :=
  orient e.life p.life ++ orient e.will p.will ++ orient f.be p.be ++
  orient f.an p.an ++ orient e.easy p.easy ++ orient f.one p.one ++
  orient f.inWord p.inWord ++ orient e.paradice p.paradice ++ orient e.death p.death

def adjusted (i j fence : Nat) :=
  fence - (if i < fence then 1 else 0) - (if j < fence then 1 else 0)

def band (i j start width : Nat) :=
  let lo := adjusted i j start
  (z32.drop lo).take (adjusted i j (start + width) - lo)

def parts (i j : Nat) : Parts :=
  let take := band i j
  ⟨take 0 4,take 4 4,take 8 2,take 10 2,take 12 4,take 16 3,take 19 2,take 21 8,take 29 5⟩

def tape (e : Outer) (f : Inner) (i j : Nat) := assemble e f (parts i j)

def short (e : Outer) (f : Inner) :=
  orient e.life (z13.take 4) ++ orient e.will ((z13.drop 4).take 4) ++
  orient f.be ((z13.drop 8).take 2) ++ orient f.an ((z13.drop 10).take 2) ++ z13.drop 12

def target (m : Reading) (u v : Word) (k : Key Char) :=
  (if m = .spelling then u = v else Near u v) ∧ v.map k = word m

def weak (m : Reading) (u x : Word) :=
  ∃ v k, target m u v k ∧ joint x v k

def strong (m : Reading) (u x : Word) :=
  ∃ v k, Runs.alphabetic k ∧ target m u v k ∧ joint z13 v k ∧ joint x v k

def edge (e : Outer) := e.life && e.paradice && !e.death

def rule (e : Outer) (m : Reading) :=
  edge e && (m != .spelling || (!e.will && !e.easy))

def start (e : Outer) (f : Inner) (jointly : Bool) :=
  if e.easy then 12 else if jointly && f.an then 10 else if jointly && f.be then 8 else 4

def regionFits (e : Outer) (f : Inner) (jointly : Bool) (i j : Nat) :=
  start e f jointly ≤ i && i < (if e.easy then 16 else 21) && 21 ≤ j && j < 29

def expected (e : Outer) (f : Inner) (m : Reading) (jointly : Bool) (i j : Nat) :=
  rule e m && (if m = .ninety then regionFits e f jointly i j else j < 4)

def Classified : Prop := ∀ e f m i j, i < j → j < 34 →
  let u := tape e f i j
  let d := short e f
  (weak m u [] ↔ expected e f m false i j = true) ∧
  (weak m u z13 ↔ expected e f m true i j = true) ∧
  (weak m u d ↔ expected e f m true i j = true) ∧
  (strong m u d ↔ expected e f m true i j = true)

def signature (e : Outer) (f : Inner) (m : Reading) :=
  ∃ i j, i < j ∧ j < 34 ∧ strong m (tape e f i j) (short e f)

def Characterization : Prop :=
  ∀ e f m, signature e f m ↔ rule e m = true

def number (m : Reading) := if m = .spelling then 16 else 64

end Zodiac.Edges
