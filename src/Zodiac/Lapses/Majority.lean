import Zodiac.Lapses.Order
import Zodiac.Lapses.Other

namespace Zodiac.Lapses

def favored (m : Mask) (l : Char) (i : Nat) :=
  let s := atSlot standard l i
  let xs := lane l m i
  decide (lost xs s < xs.count s)

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

theorem strict : ∀ m : Mask, (!eligible m || letters.all
    (fun l => (List.range (pool l).length).all (favored m l))) = true := by decide +kernel

theorem sumExact {α : Type} (xs : List α) (f g : α → Nat)
    (le : ∀ i, f i ≤ g i) (eq : (xs.map f).sum = (xs.map g).sum) :
    ∀ i ∈ xs, f i = g i := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons] at eq
    have h := sum_mono xs f g le
    have z := le a
    intro i hi
    rcases List.mem_cons.mp hi with rfl|k
    · omega
    · exact ih (by omega) i k

theorem forced {xs : List Char} {u v : Char} (h : lost xs u < xs.count u)
    (eq : unavoidable xs u = lost xs v) : v = u := by
  apply Classical.byContradiction
  intro ne
  have a : xs.count u ≤ lost xs v := by
    rw [List.count_eq_countP]
    apply List.countP_mono_left
    intro x _ e
    rw [beq_iff_eq.mp e]
    exact bne_iff_ne.mpr (Ne.symm ne)
  unfold unavoidable at eq
  omega

theorem fixed (m : Mask) (c : Schedule) (hc : legal c) (v : complete m c = 16) :
    ∀ l ∈ letters, c l = standard l := by
  have he := (fullMinimum.2.2.2.2.2 m).mp ⟨c,hc,v⟩
  have b := maskCheck m
  simp [certified,he] at b
  have a := strict m
  simp only [he,Bool.not_true,Bool.false_or] at a
  have w : bound m = cost m c := by
    have low := recognition.1 m c
    have high := remainingBound hc
    unfold complete at v
    omega
  unfold cost bound measure at w
  intro l hl
  have len := (hc l (List.mem_append_left _ hl)).1
  have row := sumExact _ _ _ (fun _ => sum_mono _ _ _ (fun _ => in_lane _ _ _)) w l hl
  apply List.ext_getElem (len.trans (order_valid l hl).1.symm)
  intro i hi hj
  have present := List.mem_range.mpr (show i < (pool l).length from len ▸ hi)
  have single := sumExact _ _ _ (fun _ => in_lane _ _ _) row i present
  have fact := List.all_eq_true.mp (List.all_eq_true.mp a l hl) i present
  have same := forced (of_decide_eq_true fact) single
  simpa only [atSlot,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj,Option.getD_some] using same

theorem order : Order := by
  intro m c h v
  have f := fixed m c h v
  exact ⟨f 'A' (by decide),f 'C' (by decide),f 'E' (by decide),
    f 'I' (by decide),f 'S' (by decide),f 'T' (by decide)⟩

end Zodiac.Lapses
