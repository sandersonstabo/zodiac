import Zodiac.Counting.Size

namespace Zodiac.Profiles

open Counting

abbrev Cells := List Nat
abbrev Edges := List (Nat × Nat)

def Pick (cells : Cells) (n : Nat) (xs : Cells) := xs.Sublist cells ∧ xs.length = n

def rest (cells xs : Cells) := cells.filter (fun i => !xs.contains i)

def Matching : Nat → Cells → Edges → Prop
  | 0, cells, pairs => cells = [] ∧ pairs = []
  | _+1, [], _ => False
  | n+1, a::xs, pairs =>
    ∃ b ∈ xs, ∃ tail, Matching n (xs.erase b) tail ∧ (a,b)::tail = pairs

def Arrangement (cells : Cells) (t p : Nat) (s : Cells × Edges) :=
  Pick cells t s.1 ∧ ∃ xs, Pick (rest cells s.1) (2*p) xs ∧ Matching p xs s.2

def combinations : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => combinations n (k+1) + combinations n k

def ways : Nat → Nat
  | 0 => 1
  | p+1 => (2*p+1) * ways p

def General : Prop :=
  ∀ (cells : Cells), cells.Nodup → ∀ t p,
    Size (Arrangement cells t p)
      (combinations cells.length t * (combinations (cells.length-t) (2*p) * ways p))

def Thirteen : Prop := Size (Arrangement (List.range 13) 3 3) 900900

end Zodiac.Profiles
