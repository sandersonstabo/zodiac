import Zodiac.Lapses.Statements

namespace Zodiac.Lapses

def standard : Schedule
  | 'A' => "GSl8".toList
  | 'C' => "e".toList
  | 'E' => "ZpW+6NE".toList
  | 'I' => "9PUk".toList
  | 'S' => "F@K7".toList
  | 'T' => "HI5L".toList
  | _ => []

def unavoidable (xs : List Char) (s : Char) := min (lost xs s) (xs.count s)

def bound (m : Mask) := measure fun l i => unavoidable (lane l m i) (atSlot standard l i)

theorem in_lane (xs : List Char) (u v : Char) : unavoidable xs u ≤ lost xs v := by
  by_cases h : u = v
  · subst v
    exact Nat.min_le_left _ _
  apply Nat.le_trans (Nat.min_le_right _ _)
  induction xs with
  | nil => simp
  | cons s xs ih =>
    by_cases a : s = u
    · subst s
      simp [lost,h] at *
      omega
    · simp [lost,List.countP_cons,a] at *
      omega

theorem sum_mono {α : Type} (xs : List α) (f g : α → Nat) (h : ∀ i, f i ≤ g i) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h a) ih

theorem bound_valid (m : Mask) (c : Schedule) : bound m ≤ cost m c := by
  unfold cost bound measure
  apply sum_mono
  intro l
  apply sum_mono
  intro i
  exact in_lane _ _ _

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

theorem order_valid : ∀ l ∈ letters, valid standard l := by
  intro l member
  have eq : letters = ['A','C','E','I','S','T'] := by decide +kernel
  rw [eq] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold valid <;> decide +kernel

theorem size_key : key.length = 54 := by decide +kernel


end Zodiac.Lapses
