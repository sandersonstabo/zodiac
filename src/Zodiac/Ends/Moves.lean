import Zodiac.Ends.Spectrum

namespace Zodiac.Ends

open Rotation

def exchangeAt (x : Word) (i j : Nat) :=
  (x.set i (x.getD j ' ')).set j (x.getD i ' ')

def stripAt (y : Word) := y.filter (fun c => z32.count c == 1)

def targetHit (y : Word) (r : Nat) :=
  ∀ c ∈ outgoing, z13.getD (((stripAt y).idxOf c+r)%13) ' ' = c

def allAt (y : Word) := ∃ r ∈ List.range 13, targetHit y r

def bothAt (y : Word) :=
  let t := project y.eraseDups initial
  reduced initial t = t ∧ predict initial t = t

def shortExchange (i j : Nat) := i = 9 ∧ j = 10

def longExchange (i j : Nat) := (i = 5 ∨ i = 6) ∧ j = 7

def Moves : Prop :=
  (∀ i j, i < j → j < 13 →
    (exactInput (exchangeAt z13 i j) ↔ shortExchange i j)) ∧
  (∀ i j, i < j → j < 32 →
    (allAt (exchangeAt z32 i j) ↔ longExchange i j ∨ (i = 7 ∧ j = 20)) ∧
    (allAt (exchangeAt z32 i j) ∧ bothAt (exchangeAt z32 i j) ↔ longExchange i j)) ∧
  (∀ i j, i < j → j < 32 →
    stripAt (exchangeAt z32 i j) = (exchangeAt z32 i j).filter
      (fun c => (exchangeAt z32 i j).count c == 1))

end Zodiac.Ends
