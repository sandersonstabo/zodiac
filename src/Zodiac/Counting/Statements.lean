import Zodiac.Completion.Inventory

namespace Zodiac.Counting

open Rotation Misprint Completion

def Size {α : Type} (P : α → Prop) (n : Nat) :=
  ∃ xs : List α, xs.Nodup ∧ xs.length = n ∧ ∀ x, x ∈ xs ↔ P x

def Reading (p : Placement) (w : Word) :=
  ∃ f k, Realized p f k ∧ Within f k ∧ long.map (fun i => k (f i)) = w

def Full (p : Placement) (w : Word) :=
  ∃ f k, Realized p f k ∧ long.map (fun i => k (f i)) = w ∧
    ∀ l ∈ w, l ∈ "ABCDEFGHIJKLMNOPQRSTUVWXYZ".toList

def Phrase (w : Word) := (w.drop 5).take 6 = "YOUAND".toList

def Total : Prop :=
  Size (fun w => ∃ p, layout p ∧ Reading p w) 341571238890152992 ∧
  Size (fun w => ∃ p, layout p ∧ Full p w) 527033202073574400

def AddedPhrase : Prop :=
  Size (fun w => (∃ p, layout p ∧ Reading p w) ∧ Phrase w) 2640537440640 ∧
  Size (fun w => (∃ p, layout p ∧ Full p w) ∧ Phrase w) 4826511360000

end Zodiac.Counting
