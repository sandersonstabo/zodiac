import Zodiac.Statements

namespace Zodiac.Agreement

abbrev Evidence := List (Char × Char)

def votes (xs : Evidence) (s : Char) := (xs.filter (fun t => t.1 == s)).map Prod.snd
def lost (xs : List Char) (c : Char) := xs.countP (· != c)

def pick (xs : List Char) : List Char → Char
  | [] => 'A'
  | c :: cs =>
    let b := pick xs cs
    if lost xs c < lost xs b then c else b

def mode (xs : Evidence) (s : Char) :=
  let ys := votes xs s
  pick ys ys

def distance (xs : Evidence) := mismatches (mode xs) xs

def Optimal : Prop := ∀ xs : Evidence, ExactMinimum xs (distance xs)

def Characterization : Prop :=
  ∀ xs : Evidence, ∀ k : Key Char, mismatches k xs = distance xs ↔
    ∀ s c, lost (votes xs s) (k s) ≤ lost (votes xs s) c

end Zodiac.Agreement
