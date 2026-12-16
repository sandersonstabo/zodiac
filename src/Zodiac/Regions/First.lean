import Zodiac.Regions.Union

namespace Zodiac.Regions

variable {α : Type}

theorem join (x : α) (as bs : Family α) :
    present x (as ++ bs) = (present x as || present x bs) := by simp [present]

theorem suffix (x : α) (as bs : Family α) :
    copies x (fresh as bs) = if present x as then 0 else if present x bs then 1 else 0 := by
  rw [fresh,stripCount,partition]

theorem first : First := by
  intro α x levels i
  induction levels generalizing i with
  | nil => simp [suffix,present]
  | cons a rest ih =>
    rw [suffix,List.findIdx_cons,List.length_cons]
    cases i with
    | zero =>
      have nil : present x ([] : Family α) = false := rfl
      cases h : present x a <;> simp [nil,h]
    | succ i =>
      rw [List.take_succ_cons,List.flatten_cons,join,List.getElem?_cons_succ]
      cases h : present x a
      · simpa [h,suffix] using ih i
      simp

end Zodiac.Regions
