import Zodiac.Sites.Statements

namespace Zodiac.Sites

def value (i : Nat) := "RADIANSINCHES".toList.getD i '.'

def forced : Edit → List Nat
  | .replace => [0,2,3,5,6,10,11,12]
  | .omit => [0,4,5,11,12]

def Classification : Prop :=
  ∀ op : Edit, ∀ site < 13,
    (∃ k : Key Char, Required k op site) ∧
    (site ∈ forced op ↔ ∀ k, Required k op site → value site ∈ "AN0M".toList.map k)

def Defeat : Prop :=
  ∃ k : Key Char, z13.map k = "ONTHEDEFEATOF".toList ∧
    Required k .replace 11 ∧ Required k .omit 11

end Zodiac.Sites
