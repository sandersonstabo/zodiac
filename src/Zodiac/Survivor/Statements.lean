import Zodiac.Flips.Physical
import Zodiac.Visible.Exhaustion
import Zodiac.Copied.Counts

namespace Zodiac.Survivor

open Rotation Runs Window Overlap
open Inverse (atPos)
open Visible (Triple)

set_option maxRecDepth 32768
set_option maxHeartbeats 72000000
set_option synthInstance.maxSize 4096

variable {w u v t x y : Word} {a b c : Char} {k : Key Char} {i j n : Nat} {d : Bool} {q : Triple}

def tape := "9CJ|#O[kMAf8?OGTR6XECH%jVDFLzPW9".toList
def folded := "zNEA0K0M[0ANM".toList
def literal := "SEVENCYFOURINCHESANDEIGHTRADIANS".toList
def phrase := "SEVENTYFOURINCHESANDEIGHTRADIANS".toList
def printed := "ESVENCFYUORINCSEHNAARTHGIEDDIANS".toList

def readings := [z13,folded]

def valid (k : Key Char) :=
  alphabetic k ∧ tape.map k = literal ∧ ∃ x ∈ readings, joint x tape k

def strong (k : Key Char) :=
  alphabetic k ∧ tape.map k = literal ∧ z32.map k = printed ∧
    joint z13 tape k ∧ joint folded tape k ∧ joint z13 z32 k

def unused := "BJKLMPQWXZ".toList
def adjacent := 'O' :: 'Y' :: unused
def options := "ABFGHIJKLMNPQRTUVWXYZ".toList

def fill (q : Triple) : Key Char
  | 'N' => q.1
  | '0' => q.2.1
  | 'K' => q.2.2
  | s => atPos literal (tape.idxOf s)

def read (k : Key Char) : Triple := (k 'N',k '0',k 'K')

def domain (q : Triple) :=
  q.1 ∈ adjacent ∧ q.2.1 ∈ unused ∧ q.2.2 ∈ options ∧ q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2

def separate (q : Triple) :=
  q.1 ≠ 'O' ∧ q.1 ≠ 'Y' ∧ q.2.2 ∉ "IUY".toList ∧ q.1 ≠ q.2.2

def pins (k : Key Char) (q : Triple) := ∀ c ∈ z13 ++ z32, k c = fill q c

def Domains : Prop :=
  ∀ k, valid k ↔ domain (read k) ∧ pins k (read k)

def Robust : Prop :=
  ∀ k, valid k ↔ strong k

def reads (x v : Word) (d : Bool) :=
  ∃ k, valid k ∧ (d → simple k) ∧ x.map k = v

def Counts : Prop :=
  ∀ x ∈ readings, ∀ d : Bool, ∃ s : List Word, s.Nodup ∧ s.length = (if d then 1440 else 2200) ∧
    ∀ v, v ∈ s ↔ reads x v d

def Attained : Prop :=
  Flips.projected 0 1 = tape ∧ Reversal.route 0 13 z13 = folded ∧
  Whole.phrase phrase ∧ Forward.Near phrase literal ∧ ∃ k, strong k ∧ simple k

end Zodiac.Survivor
