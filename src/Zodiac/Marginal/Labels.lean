import Zodiac.Marginal.Ordering

namespace Zodiac.Marginal.Ordering

open Rotation

def appearance := (z13.filter (fun c => z32.contains c)).eraseDups

def shifted (j : Nat) := z32.map fun c =>
  if appearance.contains c then appearance.getD ((appearance.idxOf c + j) % 5) ' ' else c

def profile (s : Word) (d : Nat) :=
  (edges d z13).filter fun e => (edges d s).contains e

def KnownOrders : Prop :=
  appearance = "AEzM[".toList ∧
  ((List.range 5).map fun j => (shifted j).filter (fun c => z13.contains c)) =
    [labels,"AE[zM".toList,"EzAM[".toList,"zME[A".toList,"M[zAE".toList]

def Partition : Prop :=
  ((List.range 5).map fun j => profile (shifted j) 1) =
    [[('A','M')],[('A','E')],[],[],[]] ∧
  ((List.range 5).map fun j => profile (shifted j) 2) =
    [[('E','z')],[],[('M','[')],[('[','A')],[]]

def Original : Prop :=
  ∀ j : Fin 5, retained ((shifted j.val).filter (fun c => z13.contains c)) = true ↔ j = 0

end Zodiac.Marginal.Ordering
