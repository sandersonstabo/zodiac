import Zodiac.Freedom.Statements

namespace Zodiac.Freedom

open Misprint

def AtLeast (p : Placement) (bound : Nat) (extra : Copy → Key Char → Prop) :=
  ∃ f : Copy, ∃ keys : Fin bound → Key Char,
    (∀ choice, Realized p f (keys choice) ∧ Within f (keys choice) ∧ extra f (keys choice)) ∧
    ∀ a b, (∀ i ∈ long, keys a (f i) = keys b (f i)) → a = b

def Lower : Prop :=
  ∀ p, possible p → AtLeast p 512000000000 (fun _ _ => True)

def Phrases : Prop :=
  ∀ r ∈ [15,16], AtLeast (r,23) 1280000000 (fun f k => You f k ∧ k (f 24) = 'D')

end Zodiac.Freedom
