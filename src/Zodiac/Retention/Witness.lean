import Zodiac.Retention.Free
import Zodiac.Diagnosis.Attained

namespace Zodiac.Retention

open Rotation Runs Window Overlap

set_option maxRecDepth 32768
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 2048

variable {α : Type} [DecidableEq α] {f : Key α} {k : Key Char} {p : SizeProfile}
variable {x y z t w : Word} {a b c : Char} {i j n : Nat} {pad extend : Bool}

def exampleKey (d : Char) : Key Char
  | '0' => 'F'
  | '6' => 'D'
  | '8' => 'D'
  | '9' => 'Y'
  | 'A' => 'O'
  | 'E' => 'E'
  | 'N' => 'B'
  | 'z' => 'U'
  | 'K' => 'L'
  | 'M' => 'R'
  | '[' => 'W'
  | 'C' => 'O'
  | 'J' => 'E'
  | '|' => 'P'
  | '#' => 'D'
  | 'O' => d
  | 'k' => 'T'
  | 'f' => 'A'
  | '?' => 'I'
  | 'R' => 'N'
  | 'T' => 'S'
  | 'G' => 'A'
  | 'X' => 'N'
  | 'F' => 'A'
  | 'D' => 'N'
  | 'V' => 'I'
  | 'j' => 'N'
  | '%' => 'C'
  | 'H' => 'H'
  | 'L' => 'B'
  | 'P' => 'F'
  | 'W' => 'L'
  | _ => 'A'

def valid (d : Char) :=
  let k := exampleKey d
  conjunctionShape (some d) true k ∧ alphabetic k ∧ simple k ∧ run k 0 25 6 ∧
    Diagnosis.fits k longest z32

instance (d : Char) : Decidable (valid d) := by
  unfold valid conjunctionShape Terms.position alphabetic simple run link
  dsimp only
  infer_instance

theorem freeAltered : FreeAltered := by
  intro d m
  have ok : ∀ c ∈ Forward.options true, valid c := by decide +kernel
  obtain ⟨p,a,s,r,f⟩ := ok d m
  exact ⟨exampleKey d,p,a,s,r,Diagnosis.solved f⟩

end Zodiac.Retention
