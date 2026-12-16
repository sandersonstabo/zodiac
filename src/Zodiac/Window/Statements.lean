import Zodiac.Runs.Reduced
import Zodiac.Runs.Support
import Zodiac.Marginal.Spare

namespace Zodiac.Window

open Rotation Runs Counting

def profile (pad : Bool) (p : SizeProfile) : SizeProfile :=
  fun a => if pad then max 1 (p a) else p a

def small (pad : Bool) := profile pad early
def large (pad : Bool) := profile pad late
def sharedSize (pad : Bool) : SizeProfile := fun a => min (small pad a) (large pad a)

def useBoth (pad : Bool) := if pad then Partial.alphabet else active
def multiple := "ADEILNORST".toList
def long := "LOS".toList
def lone (pad : Bool) := if pad then "CGJKMQVXZ".toList else singles
def signs := "AN0KEzM[".toList
def leadingCount (extend : Bool) := if extend then 4 else 3
def width (extend : Bool) := if extend then 6 else 5

def fits (k : Key Char) (p : SizeProfile) :=
  ∀ a, ∃ w : Word, w.Nodup ∧ w.length = p a ∧
    Fragment w (project k a z13.eraseDups) ∧ Fragment w (project k a z32)

def witness (k : Key Char) (extend : Bool) (x : Word) :=
  alphabetic k ∧ simple k ∧ run k 0 25 (width extend) ∧ z13.map k = x

def fixed (pad extend : Bool) (x : Word) :=
  ∃ k, witness k extend x ∧ fits k (small pad) ∧ fits k (large pad)

def separate (pad extend : Bool) (x : Word) :=
  (∃ k, witness k extend x ∧ fits k (small pad)) ∧
  (∃ k, witness k extend x ∧ fits k (large pad))

def basic (pad extend : Bool) (v : Word) :=
  v.length = 8 ∧ v.Nodup ∧ v ⊆ useBoth pad ∧ v.take (leadingCount extend) ⊆ multiple

def occupied (pad : Bool) (v : Word) := lone pad ⊆ v ∧ long ⊆ v.take 6

def strict (pad extend : Bool) (v : Word) :=
  basic pad extend v ∧ v.take 1 ⊆ long ∧ ¬ occupied pad v

def accepts (P : Word → Prop) (x : Word) :=
  ∃ k : Key Char, P (signs.map k) ∧ z13.map k = x

def Extension : Prop :=
  ∀ pad extend x, fixed pad extend x ↔ accepts (strict pad extend) x

def Variable : Prop :=
  ∀ pad extend x, separate pad extend x ↔ accepts (basic pad extend) x

def Limit : Prop :=
  ∀ {α : Type} [DecidableEq α] (k : Key α), reduced k → ¬ run k 0 25 7

def Counts : Prop :=
  Size (fixed false false) 222066432 ∧ Size (fixed false true) 86362416 ∧
  Size (fixed true false) 872182080 ∧ Size (fixed true true) 265446720 ∧
  Size (separate false false) 740275200 ∧ Size (separate false true) 287884800 ∧
  Size (separate true false) 2907273600 ∧ Size (separate true true) 884822400

end Zodiac.Window
