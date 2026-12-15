namespace Zodiac.Appearances

def picks {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
    let rest := picks xs
    rest ++ rest.map (x :: ·)

def binom : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => binom n k + binom n (k+1)

def weight (t n : Nat) : Int :=
  if (n-t)%2 = 0 then binom n t else -(binom n t : Int)

def nonempty (n : Nat) : Int :=
  if n = 0 then 0 else if n%2 = 0 then -1 else 1

abbrev Record := List Nat × List Nat
abbrev Cell := Nat × Nat

def appearances (r : Record) : List Cell :=
  (picks r.1).flatMap fun a => (picks r.2).map (fun b => (a.length,b.length))

def recover (selections : List Cell) (f g : Nat → Int) : Int :=
  (selections.map fun c => f c.1 * g c.2).sum

def Inversion : Prop :=
  ∀ (records : List Record) (a b : Nat),
    recover (records.flatMap appearances) (weight a) (weight b) =
    ((records.filter fun p => p.1.length == a && p.2.length == b).length : Int)

def Both : Prop :=
  ∀ records : List Record, recover (records.flatMap appearances) nonempty nonempty =
    ((records.filter fun p => 0 < p.1.length && 0 < p.2.length).length : Int)

def Frequency : Prop :=
  ∀ (xs : List Nat) (n : Nat),
    ((picks xs).filter fun t => t.length == n).length = binom xs.length n

end Zodiac.Appearances
