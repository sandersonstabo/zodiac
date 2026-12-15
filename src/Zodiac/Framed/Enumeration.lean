import Zodiac.Framed.Choices

namespace Zodiac.Framed

open Rotation Partial Counting

inductive Selection where
  | all | early | c | h | e
deriving DecidableEq

def allowed (s : Selection) (w : Framed.Reading) :=
  inputs w ⊆ alphabet ∧ Base w ∧ (match s with
    | .all => True
    | .early => Early w
    | .c => LastC w
    | .h => LastH w
    | .e => LastE w)

def nRule (s : Selection) (n : Char) :=
  decide (n ∉ "RADNS".toList) &&
    match s with
    | .all => true
    | .early => decide (n ∉ "CHE".toList)
    | .c => n == 'C'
    | .h => n == 'H'
    | .e => n == 'E'

def eRule (s : Selection) (n e : Char) :=
  e != n && e != 'I' &&
    match s with
    | .h => e == 'N'
    | .e => e == 'C'
    | _ => true

def zRule (s : Selection) (z : Char) :=
  z != 'I' &&
    match s with
    | .c => z == 'C'
    | .h => z == 'H'
    | .e => z == 'E'
    | _ => true

def kRule (s : Selection) (e k : Char) :=
  k != 'I' &&
    match s with
    | .c => k != 'S' && decide (e ∈ "NHE".toList → e ≠ k)
    | .e => k != 'N'
    | _ => true

def choices (s : Selection) : Choices :=
  ⟨alphabet.filter (nRule s),fun n => alphabet.filter (eRule s n),
    alphabet.filter (zRule s),fun e => alphabet.filter (kRule s e)⟩

theorem valid (s : Selection) : (choices s).Valid := by
  have unique : alphabet.Nodup := by decide +kernel
  exact ⟨List.filter_sublist.nodup unique,fun _ => List.filter_sublist.nodup unique,
          List.filter_sublist.nodup unique,fun _ => List.filter_sublist.nodup unique⟩

theorem accepts (s : Selection) (w : Framed.Reading) : (choices s).Admits w ↔ allowed s w := by
  have domain : inputs w ⊆ alphabet ↔
      w.e ∈ alphabet ∧ w.n ∈ alphabet ∧ w.z ∈ alphabet ∧ w.k ∈ alphabet := by
    simp [inputs,List.subset_def]
  cases s <;>
    simp [choices,Choices.Admits,nRule,eRule,zRule,kRule,allowed,domain,Base,Early,LastC,LastH,LastE] <;>
    grind

theorem counted (s : Selection) : Size (allowed s) (choices s).count :=
  ((choices s).size (valid s)).transport (accepts s)

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

theorem allBase : Size (allowed .all) 315625 := by
  rw [← show (choices .all).count = 315625 by decide +kernel]
  exact counted _

theorem atFront : Size (allowed .early) 270625 := by
  rw [← show (choices .early).count = 270625 by decide +kernel]
  exact counted _

theorem tailC : Size (allowed .c) 573 := by
  rw [← show (choices .c).count = 573 by decide +kernel]
  exact counted _

theorem tailH : Size (allowed .h) 25 := by
  rw [← show (choices .h).count = 25 by decide +kernel]
  exact counted _

theorem tailE : Size (allowed .e) 24 := by
  rw [← show (choices .e).count = 24 by decide +kernel]
  exact counted _

end Zodiac.Framed
