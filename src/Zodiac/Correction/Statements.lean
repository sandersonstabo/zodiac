import Zodiac.Transfer.Classification
import Zodiac.Copied.Alignment

namespace Zodiac.Correction

open Rotation Overlap Transfer
open Inverse (atPos)
open Forward (Near fill change clean)

set_option maxRecDepth 32768
set_option maxHeartbeats 120000000
set_option synthInstance.maxSize 4096

inductive Action where
  | drop
  | insert
  | replace
  | swap
  deriving DecidableEq

def cut (a : Action) (w : Word) : Word :=
  match a, w with
  | .drop, _::t => t
  | .insert, t => ' '::t
  | .replace, _::t => ' '::t
  | .swap, p::q::t => q::p::t
  | _, t => t

def repair (u : Word) (a : Action) (i : Nat) := u.take i ++ cut a (u.drop i)

def seventyTwo := "SEVENTYTWOINCHESPLUSEIGHTRADIANS".toList
def seventyFour := Survivor.phrase
def reduced := "SEVENTYTWOINCHESANDEIGHTRADIANS".toList
def ninety := "NINETYINCHESANDAQUARTEROFARADIAN".toList

def alternatives := [
  "|J9C#Ok[MA8f?ORT6XGFECH%jVDLzPW9".toList,
  "|J9C#Ok[MA8f?ORTXGF6ECH%jVDLzPW9".toList,
  "|J9C#Ok[MA8f?ORXGTF6ECH%jVDLzPW9".toList,
  "|J9C#Ok[MAf8?ORXGTF6ECH%jVDLzPW9".toList]

def unknown (b : Char) := b ∉ z13 ++ z32

def named (s : String) (b : Char) := b ∈ s.toList ∨ unknown b

def answer (u v w : Word) : Prop :=
  (u = Survivor.tape ∧
    ((w = reduced ∧ v = u.eraseIdx 13) ∨
      (w = seventyTwo ∧ ((∃ b, named "VK" b ∧ v = u.set 5 b) ∨
                            (∃ b, named "jK" b ∧ v = u.set 13 b))) ∨
      (w = seventyFour ∧ ((∃ b, named "VK" b ∧ v = u.set 5 b) ∨
                             (∃ b, named "N0K" b ∧ v = u.set 13 b))))) ∨
  (u ∈ alternatives ∧ w = ninety ∧ v = u.set 13 '|')

def admits (u v x : Word) (k : Key Char) :=
  Near u v ∧ Whole.phrase (v.map k) ∧ joint x v k

def Necessary : Prop := ∀ i j, i < j → j < 34 → ∀ x ∈ Survivor.readings, ∀ k v,
  admits (Flips.projected i j) v x k → answer (Flips.projected i j) v (v.map k)

def Sufficient : Prop := ∀ u v w, answer u v w → ∃ i j, i < j ∧ j < 34 ∧ Flips.projected i j = u ∧
  ∃ k, Runs.alphabetic k ∧ v.map k = w ∧ ∀ x ∈ Survivor.readings, admits u v x k

def Exclusive : Prop := ∀ i j, i < j → j < 34 → ∀ x ∈ Survivor.readings, ∀ k v,
  let u := Flips.projected i j
  admits u v x k → ∃ n, n ∈ [5,13] ∧ atPos u n = 'O' ∧
    (v = u.eraseIdx n ∨ ∃ b, b ≠ 'O' ∧ v = u.set n b)

end Zodiac.Correction
