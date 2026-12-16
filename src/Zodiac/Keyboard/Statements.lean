import Std

namespace Zodiac.Keyboard

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

variable {α β : Type} {n j m : Nat} {xs : List α} {ys : List β}

def total (us : List α) (f : α → Nat) := (us.map f).sum

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, j+1 => choose n (j+1) + choose n j

abbrev Board (α : Type) := List (α → Bool)

def score : Board α → List α → Nat
  | r::rs, a::as => score rs as + (r a).toNat
  | _, _ => 0

variable [DecidableEq α]

def draws : Nat → List α → List (List α)
  | 0, _ => [[]]
  | n+1, us => us.flatMap fun a => (draws n (us.erase a)).map (a :: ·)

def rooks : Board α → List α → Nat → Nat
  | _, _, 0 => 1
  | [], _, _+1 => 0
  | r::rs, us, i+1 => rooks rs us (i+1) +
      total us fun a => if r a then rooks rs (us.erase a) i else 0

def histogram (rs : Board α) (us : List α) (i : Nat) :=
  total (draws us.length us) (fun p => if score rs p = i then 1 else 0)

def Moments : Prop :=
  ∀ {α : Type} [DecidableEq α] (rs : Board α) (us : List α), us.Nodup →
    rs.length = us.length → ∀ i,
      total (List.range (rs.length+1)) (fun h => choose h i * histogram rs us h) =
        fact (us.length - i) * rooks rs us i

def Recovery : Prop :=
  ∀ {α : Type} [DecidableEq α] (rs : Board α) (us : List α), us.Nodup →
    rs.length = us.length → ∀ i, i ≤ rs.length →
      histogram rs us i = fact (us.length-i) * rooks rs us i -
        total (List.range (rs.length+1)) (fun h => if i < h then choose h i * histogram rs us h else 0)

end Zodiac.Keyboard
