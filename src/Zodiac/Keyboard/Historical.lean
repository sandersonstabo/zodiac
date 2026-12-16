import Zodiac.Keyboard.Bound
import Zodiac.Controls.Statements

namespace Zodiac.Keyboard

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

variable {α β : Type} {n j m : Nat} {xs : List α} {ys : List β}

abbrev Slot := Char × Char

def area (c : Char) :=
  let i := "QWERTYUIOPASDFGHJKLZXCVBNM".toList.idxOf c
  if i < 10 then (0,4*i) else if i < 19 then (1,4*(i-10)+1) else (2,4*(i-19)+3)

def adjacent (a b : Char) : Bool :=
  let (u,x) := area a.toUpper
  let (v,y) := area b
  let dy := u-v+(v-u)
  let dx := x-y+(y-x)
  (dy == 0 && dx == 4) || (dy == 1 && dx < 4)

def eligible (a : Char) := "ABCDEFGHIJKLMNOPQRSTUVWXYZbcdefjklpqrty".toList.contains a

def pool (later only : Bool) :=
  let all := if later then Capacities.later else Lapses.key
  if only then all.filter (fun p => eligible p.1) else all

def board (xs : List Slot) : Board Slot :=
  xs.map fun a b => eligible a.1 && adjacent a.1 b.2

def ready (later only : Bool) (n v r : Nat) :=
  let xs := pool later only
  xs.Nodup ∧ xs.length = n ∧ score (board xs) xs = v ∧ rooks (board xs) xs 1 = r

instance (later only : Bool) (n v r : Nat) : Decidable (ready later only n v r) := by
  unfold ready
  dsimp only
  infer_instance

def Historical : Prop :=
  ready false false 54 10 338 ∧ ready false true 36 10 227 ∧
  ready true false 63 5 365 ∧ ready true true 35 5 206

def Chances : Prop :=
  ∀ only : Bool, let xs := pool true only
    fact xs.length < 3 * hits (board xs) xs (score (board xs) xs)

theorem historical : Historical := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem enough {n r : Nat} {only : Bool} (h : ready true only n 5 r)
    (value : 10 * fact n + (fact (n-2) * (r*r) + 60 * fact n) < 18 * (fact (n-1) * r)) :
    let us := pool true only
    fact us.length < 3 * hits (board us) us (score (board us) us) := by
  obtain ⟨nd,len,sc,edges⟩ := h
  have proof := lower (board (pool true only)) nd (by simp [board])
  rw [len,edges] at proof
  dsimp only
  rw [sc,len]
  omega

theorem chances : Chances := by
  intro only
  cases only
  · exact enough historical.2.2.1 (by decide +kernel)
  · exact enough historical.2.2.2 (by decide +kernel)

end Zodiac.Keyboard
