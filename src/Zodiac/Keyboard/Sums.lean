import Zodiac.Keyboard.Statements

namespace Zodiac.Keyboard

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

variable {α β : Type} {n j m : Nat} {xs : List α} {ys : List β}

theorem head (x : α) (f : α → Nat) : total (x::xs) f = f x + total xs f := by
  simp [total]

theorem replace {f g : α → Nat} (agree : ∀ x ∈ xs, f x = g x) : total xs f = total xs g :=
  congrArg List.sum (List.map_congr_left agree)

theorem add (f g : α → Nat) :
    total xs (fun a => f a + g a) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [head,head,head,ih]; omega

theorem mul (k : Nat) (f : α → Nat) :
    total xs (fun a => k * f a) = k * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => rw [head,head,ih,Nat.mul_add]

theorem constant (xs : List α) (n : Nat) : total xs (fun _ => n) = xs.length * n := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => rw [head,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem zero (xs : List α) : total xs (fun _ => 0) = 0 := by rw [constant,Nat.mul_zero]

theorem swap (f : α → β → Nat) :
    total xs (fun a => total ys (f a)) = total ys (fun b => total xs (fun a => f a b)) := by
  induction xs with
  | nil =>
    change 0 = total ys (fun _ => 0)
    rw [zero]
  | cons x xs ih =>
    rw [head,ih,← add]
    apply replace
    intro b _
    rw [head]

theorem flat (g : α → List β) (f : β → Nat) :
    total (xs.flatMap g) f = total xs (fun a => total (g a) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [head,←ih,List.flatMap_cons]
    simp [total]

theorem mapped (g : α → β) (f : β → Nat) :
    total (xs.map g) f = total xs (fun a => f (g a)) := by simp [total,Function.comp_def]

theorem gate (p : Bool) (f : α → Nat) :
    (if p then total xs f else 0) = total xs (fun b => if p then f b else 0) := by
  cases p <;> simp [zero]

theorem restrict (p : α → Bool) (f : α → Nat) :
    total (xs.filter p) f = total xs (fun a => if p a then f a else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons,head]
    cases he : p x <;> simp [head,ih]

variable [DecidableEq α]

theorem exchange (nd : xs.Nodup) (f : α → α → Nat) :
    total xs (fun a => total (xs.erase a) (f a)) =
      total xs (fun b => total (xs.erase b) (fun a => f a b)) := by
  have rows (g : α → α → Nat) :
      total xs (fun a => total (xs.erase a) (g a)) =
        total xs (fun a => total xs (fun b => if b != a then g a b else 0)) := by
    apply replace
    intro a _
    rw [nd.erase_eq_filter,restrict]
  rw [rows,rows (fun b a => f a b),swap]
  apply replace
  intro b _
  apply replace
  intro a _
  simp [ne_comm]

theorem dropSum (nd : xs.Nodup) (a : α) (f : α → Nat) :
    total (xs.erase a) f = total xs (fun b => if b = a then 0 else f b) := by
  rw [nd.erase_eq_filter,restrict]
  apply replace
  intro b _
  simp

end Zodiac.Keyboard
