import Zodiac.Marginal.Three
import Zodiac.Distance.Labels

namespace Zodiac.Marginal

open Rotation Counting Distance

def variableSigns := "EK[".toList
def core := "ANz0M".toList
def variableRow (xs : Word) := xs.filter variableSigns.contains

def Spacing : Prop :=
  (variableRow z13 = variableSigns) ∧
  (z13.filter core.contains).eraseDups = core ∧
  (∀ i ∈ List.range 13, (variableRow ((z13.drop i).take 4)).length ≤ 1) ∧
  variableRow ((z13.drop 1).take 5) = "EK".toList ∧
  variableRow ((z13.drop 5).take 5) = "K[".toList

def Coverage : Prop :=
  ∀ letters : Word, letters.Nodup → letters.length = 26 →
  Size (Draw z13 (Grid z13 (fun _ => letters))) 208827064576

end Zodiac.Marginal
