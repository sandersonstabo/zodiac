import Std

namespace Zodiac

def symbols (text : String) : List Char :=
  text.toList.filter fun c => c != '\n' && c != '\r'

def z13 := symbols (include_str "../../data/raw/z13.txt")
def z32 := symbols (include_str "../../data/raw/z32.txt")

abbrev Short (α : Type) := Fin 13 → α
abbrev Long (α : Type) := Fin 32 → α
abbrev Key (α : Type) := Char → α

def shortSign (i : Fin 13) := z13.getD i.val ' '
def longSign (i : Fin 32) := z32.getD i.val ' '

def Fits {α : Type} (key : Key α) (x : Short α) (y : Long α) : Prop :=
  (∀ i, key (shortSign i) = x i) ∧ (∀ j, key (longSign j) = y j)

def ShortRules {α : Type} (x : Short α) : Prop :=
  x 0 = x 11 ∧ x 2 = x 10 ∧ x 4 = x 6 ∧ x 4 = x 8 ∧ x 7 = x 12

def LongRules {α : Type} (y : Long α) : Prop :=
  y 0 = y 25 ∧ y 1 = y 31 ∧ y 5 = y 13

def Links {α : Type} (x : Short α) (y : Long α) : Prop :=
  x 0 = y 8 ∧ x 1 = y 26 ∧ x 7 = y 9 ∧ x 9 = y 7 ∧ x 3 = y 28

def DirectCriterion : Prop :=
  ∀ {α : Type} (x : Short α) (y : Long α),
    (∃ key, Fits key x y) ↔ ShortRules x ∧ LongRules y ∧ Links x y

def EndsInches (y : Long Char) : Prop :=
  y 26 = 'I' ∧ y 27 = 'N' ∧ y 28 = 'C' ∧ y 29 = 'H' ∧ y 30 = 'E' ∧ y 31 = 'S'

def EndingCriterion : Prop :=
  ∀ x : Short Char, (∃ y key, Fits key x y ∧ EndsInches y) ↔
    ShortRules x ∧ x 1 = 'I' ∧ x 3 = 'C'

def observations (short ending : String) : List (Char × Char) :=
  z13.zip short.toList ++ (z32.drop (32 - ending.length)).zip ending.toList

def mismatches (key : Key Char) (evidence : List (Char × Char)) : Nat :=
  (evidence.map fun p => if key p.1 = p.2 then 0 else 1).sum

def ExactMinimum (evidence : List (Char × Char)) (cost : Nat) : Prop :=
  (∀ key, cost ≤ mismatches key evidence) ∧ ∃ key, mismatches key evidence = cost

def NeumanMinimum : Prop :=
  ExactMinimum (observations "ALFREDENEUMAN" "") 1 ∧
  ExactMinimum (observations "ALFREDENEUMAN" "INCHES") 3

end Zodiac
