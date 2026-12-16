import Zodiac.Keyboard.Recovery

namespace Zodiac.Keyboard

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

variable {α β : Type} {n j m : Nat} {xs : List α} {ys : List β}

theorem monotone {f g : α → Nat} (le : ∀ a ∈ xs, f a ≤ g a) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    rw [head,head]
    exact Nat.add_le_add (le a List.mem_cons_self) (ih (fun b m => le b (List.mem_cons_of_mem _ m)))

theorem one (h : Nat) : choose h 1 = h := by
  induction h with
  | zero => rfl
  | succ i ih => rw [choose,ih,choose]

theorem polynomial (h : Nat) :
    18 * choose h 1 ≤ 2 * choose h 2 + 60 + 30 * (if 5 ≤ h then 1 else 0) := by
  have small : ∀ i ∈ List.range 11,
      18 * choose i 1 ≤ 2 * choose i 2 + 60 + 30 * (if 5 ≤ i then 1 else 0) := by decide +kernel
  induction h with
  | zero => exact small _ (by decide)
  | succ h ih =>
    by_cases lo : h < 10
    · exact small _ (List.mem_range.mpr (by omega))
    rw [one,choose,one]
    rw [one] at ih
    have he : choose h (1+1) = choose h 2 := rfl
    rw [ite_eq_left (show 5 ≤ h from by omega)] at ih
    rw [ite_eq_left (show 5 ≤ h+1 from by omega)]
    omega

variable [DecidableEq α]

def hits (rows : Board α) (slots : List α) (h : Nat) :=
  total (draws slots.length slots) (fun p => if h ≤ score rows p then 1 else 0)

theorem deleteOne (rows : Board α) (nd : xs.Nodup) (a : α) :
    rooks rows (xs.erase a) 1 ≤ rooks rows xs 1 := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    simp only [rooks]
    apply Nat.add_le_add ih
    rw [dropSum nd]
    apply monotone
    intro b _
    split
    · exact Nat.zero_le _
    exact Nat.le_refl _

theorem twoSteps (rows : Board α) (nd : xs.Nodup) :
    2 * rooks rows xs 2 ≤ rooks rows xs 1 * rooks rows xs 1 := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    let s := total xs (fun a => if r a then 1 else 0)
    let e := rooks rs xs 1
    let t := total xs fun a => if r a then rooks rs (xs.erase a) 1 else 0
    have up : t ≤ e * s := by
      unfold t s
      rw [←mul]
      apply monotone
      intro a _
      cases h : r a with
      | false => simp
      | true => simpa [e] using deleteOne rs nd a
    simp only [rooks]
    change 2 * (rooks rs xs 2 + t) ≤ (e+s) * (e+s)
    have expand : (e+s)*(e+s) = e*e + 2*(e*s) + s*s := by
      rw [Nat.mul_add,Nat.add_mul,Nat.add_mul,Nat.mul_comm s e]
      omega
    rw [expand]
    change 2 * rooks rs xs 2 ≤ e*e at ih
    omega

theorem lower (rows : Board α) (nd : xs.Nodup) (eq : rows.length = xs.length) :
    18 * (fact (xs.length-1) * rooks rows xs 1) ≤
      fact (xs.length-2) * (rooks rows xs 1 * rooks rows xs 1) +
        60 * fact xs.length + 30 * hits rows xs 5 := by
  have v : total (draws xs.length xs) (fun p => 18 * choose (score rows p) 1) ≤
      total (draws xs.length xs) (fun p => 2 * choose (score rows p) 2 + 60 +
        30 * (if 5 ≤ score rows p then 1 else 0)) := monotone (fun p _ => polynomial _)
  rw [add,add,mul,mul,mul] at v
  have number : (draws xs.length xs).length = fact xs.length := by
    simpa only [constant,Nat.mul_one] using allDraws (xs := xs) rfl
  rw [constant,number,Nat.mul_comm _ 60] at v
  change 18 * moment xs.length rows xs 1 ≤
    2 * moment xs.length rows xs 2 + 60 * fact xs.length + 30 * hits rows xs 5 at v
  rw [matching nd rfl eq,matching nd rfl eq] at v
  apply Nat.le_trans v
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  rw [← Nat.mul_assoc,Nat.mul_comm 2,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (twoSteps rows nd)

end Zodiac.Keyboard
