import Zodiac.Misprint.Vocabulary

namespace Zodiac.Freedom

open Rotation Misprint

def Family (p : Placement) (n m : Nat) (extra : Copy → Key Char → Prop) : Prop :=
  ∃ f : Copy, ∃ keys : (Fin n → Fin m) → Key Char,
    (∀ choice, Realized p f (keys choice) ∧ Within f (keys choice) ∧ extra f (keys choice)) ∧
    ∀ a b, (∀ i ∈ long, keys a (f i) = keys b (f i)) → a = b

def Many : Prop :=
  ∀ p, possible p → Family p 9 20 (fun _ _ => True)

def ManyPhrases : Prop :=
  ∀ r ∈ [15,16], Family (r,23) 7 20 (fun f k => You f k ∧ k (f 24) = 'D')

end Zodiac.Freedom
