import Zodiac.Exempt.Distinct

namespace Zodiac.Exempt

open Rotation Runs Window Inverse
open Whole (reading)
open Connected (rotates)

set_option maxRecDepth 32768
set_option maxHeartbeats 96000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {l : Links} {u v w x y z e : Word} {i j n : Nat} {a b c : Char}

def allSettings : List Links := [⟨false,false,false⟩,⟨true,false,false⟩,⟨false,true,false⟩,⟨true,true,false⟩]

def predicted (y : Word) (l : Links) :=
  (base y).length + (if l.left ∧ value y 'L' ∉ base y then 1 else 0) +
    (if l.circle ∧ value y 'P' ∉ base y then 1 else 0)

def accurate (y : Word) :=
  value y 'L' ≠ value y 'P' ∧ ∀ l ∈ allSettings,
    (minimum l y).Nodup ∧ (minimum l y).length = predicted y l ∧ (if l.circle then 2 else 1) ≤ (minimum l y).length

instance (y : Word) : Decidable (accurate y) := by
  unfold accurate
  infer_instance

def Additive : Prop := ∀ y, reading y → ∀ l,
  value y 'L' ≠ value y 'P' ∧ (minimum l y).length = predicted y l

def histogram (ys : List Word) (l : Links) :=
  let counts := ys.map (fun y => (minimum l y).length)
  [1,2,3,4,5].map (fun i => counts.count i)

def summary (ys : List Word) :=
  (allSettings.map (histogram ys),
    (ys.filter fun y => !(base y).contains (value y 'L')).length,
    (ys.filter fun y => !(base y).contains (value y 'P')).length)

def Census : Prop :=
  ∃ ys : List Word, ys.Nodup ∧ (∀ y, y ∈ ys ↔ reading y) ∧
    summary ys = ([[23,56,35,4,0],[4,38,58,18,0],[0,23,67,25,3],[0,4,39,68,7]],70,106)

end Zodiac.Exempt
