import Zodiac.Agreement.Statements

namespace Zodiac.Reversal

def readCells : List Char → Nat → List Nat
  | [], n => if n = 0 then [] else [n]
  | c :: cs, n =>
    if c = '\t' ∨ c = '\n' then n :: readCells cs 0
    else if '0' ≤ c ∧ c ≤ '9' then readCells cs (10*n + (c.toNat - 48))
    else [0]

def source : List Nat := readCells (include_str "../../../data/solutions/z340-route.tsv").toList 0

def template : List Nat :=
  [4,3,2,1,5,6,7,8,10,9,12,11,13,14,15,16,19,18,17,21,20,29,28,27,26,25,24,23,22,30,31,32,33,34]

def segment (start n : Nat) :=
  (template.filter (fun i => start < i && i ≤ start+n)).map (fun i => i-start-1)

def move {n : Nat} (start : Nat) (i : Fin n) : Fin n :=
  let j := (segment start n).getD i.val n
  if h : j < n then ⟨j,h⟩ else i

def route (start n : Nat) (w : List Char) :=
  (segment start n).map fun i => w.getD i ' '

def FitsAt {α : Type} (a b : Nat) (key : Key α) (x : Short α) (y : Long α) :=
  (∀ i, key (shortSign (move a i)) = x i) ∧ ∀ j, key (longSign (move b j)) = y j

def File : Prop :=
  source.length = 340 ∧ ((source.filter (· > 306)).map fun i => i-306) = template

def SelfInverse : Prop :=
  (∀ a : Fin 22, (segment a.val 13).length = 13 ∧
    ∀ i : Fin 13, move a.val (move a.val i) = i) ∧
  (∀ b : Fin 3, (segment b.val 32).length = 32 ∧
    ∀ i : Fin 32, move b.val (move b.val i) = i)

def General : Prop :=
  ∀ {α : Type} (a : Fin 22) (b : Fin 3) (x : Short α) (y : Long α),
    (∃ key, FitsAt a.val b.val key x y) ↔
      ShortRules (x ∘ move a.val) ∧ LongRules (y ∘ move b.val) ∧
      Links (x ∘ move a.val) (y ∘ move b.val)

def First : Prop :=
  ∀ {α : Type} (x : Short α) (y : Long α),
    (∃ key, FitsAt 0 0 key x y) ↔
      (x 3 = x 10 ∧ x 1 = x 11 ∧ x 4 = x 6 ∧ x 4 = x 9 ∧ x 7 = x 12) ∧
      (y 3 = y 24 ∧ y 2 = y 31 ∧ y 5 = y 13) ∧
      (x 3 = y 9 ∧ x 2 = y 23 ∧ x 7 = y 8 ∧ x 8 = y 7 ∧ x 0 = y 21)

def Alternative : Prop :=
  ∀ {α : Type} (y : Long α),
    (∃ b : Fin 3, LongRules (y ∘ move b.val)) ↔
      y 5 = y 13 ∧ ((y 3 = y 24 ∧ y 2 = y 31) ∨ (y 2 = y 22 ∧ y 1 = y 31) ∨
        (y 1 = y 20 ∧ y 0 = y 31))

def proposals := ["ESTIMATEFOURRADIANSANDFIVEINCHES", "INTHREEANDTHREEEIGHTHSRADIANSTEN",
  "OKAYISEVENINSSOUTHOFDIABLOMTPEAK", "THREERADIANSFROMMOUNTAREATWOINCH"]

def observed (b : Nat) (text : String) := (route b 32 z32).zip text.toList

def PublicCosts : Prop :=
  ∀ b : Fin 3, ∀ j : Fin 4, ExactMinimum (observed b.val (proposals.getD j.val ""))
    ([[2,2,2,2],[1,1,0,0],[2,2,2,2]].getD b.val [] |>.getD j.val 99)

def shortObserved (a : Nat) := (route a 13 z13).zip "ALFREDENEUMAN".toList

def ShortCosts : Prop :=
  ∀ a : Fin 22, ExactMinimum (shortObserved a.val)
    ([3,4,5,4,4,5,3,3,4,3,3,3,4,3,4,5,5,5,4,5,4,5].getD a.val 99)

end Zodiac.Reversal
