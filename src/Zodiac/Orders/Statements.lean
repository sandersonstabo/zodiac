import Zodiac.Panel.Statements
import Zodiac.Reversal.Statements

namespace Zodiac.Orders

open Rotation Counting Panel Multiplicity

def same (s t : Word) := s ⊆ t ∧ t ⊆ s

def Fixed : Prop :=
  ∀ s t : Word, same s t → ∀ P : Key Char → Prop, ∀ n, Size (Draw s P) n ↔ Size (Draw t P) n

def Shared (k : Key Char) := Upper k z13 ∧ Extendable k

def Population : Prop :=
  ∀ signs : Word, same signs z13 →
    Size (Draw signs Shared) 128970316800 ∧ Size (Draw signs Eligible) 23023311208 ∧
    Size (Draw signs (fun k => Eligible k ∧ Covering.Avoids k)) 21589303680 ∧
    Size (fun w => Draw signs Shared w ∧ ¬Draw signs Eligible w) 105947005592

def affine (start step : Nat) : Word :=
  (List.range 13).map fun j => z13.getD ((start + step * j) % 13) ' '

def strides := (List.range 12).flatMap fun s => (List.range 13).map fun j => affine j (s+1)
def endings := (List.range 22).map fun i => Reversal.route i 13 z13
def historical := endings ++ strides

def Routes : Prop :=
  endings.length = 22 ∧ strides.length = 156 ∧ historical.Nodup ∧
  affine 0 1 = z13 ∧ affine 0 19 = affine 0 6 ∧
  ∀ signs ∈ historical, signs.Perm z13

def recovery (s t w : Word) : Word :=
  t.map fun c => w.getD (s.idxOf c) ' '

def Inverse : Prop :=
  ∀ s t : Word, same s t → ∀ (P : Key Char → Prop) (w : Word), Draw s P w →
    Draw t P (recovery s t w) ∧ recovery t s (recovery s t w) = w

end Zodiac.Orders
