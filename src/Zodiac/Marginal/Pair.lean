import Zodiac.Marginal.Statements

namespace Zodiac.Marginal

theorem replace (xs : List Nat) (f g : Row) (h : ∀ i ∈ xs, f i = g i) :
    total xs f = total xs g := by
  unfold total
  rw [List.map_congr_left h]

theorem plus (xs : List Nat) (f g : Row) :
    total xs (fun i => f i + g i) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem times (xs : List Nat) (m : Nat) (f : Row) :
    total xs (fun i => m * f i) = m * total xs f := by
  induction xs <;> simp_all [total,Nat.mul_add]

theorem after (xs : List Nat) (f : Row) (m : Nat) :
    total xs (fun i => f i * m) = total xs f * m := by
  induction xs <;> simp_all [total,Nat.add_mul]

theorem pick (xs : List Nat) (f : Row) (i : Nat) (hi : i ∈ xs) :
    total xs f = f i + total (xs.erase i) f := by
  induction xs with
  | nil => simp at hi
  | cons a as ih =>
    by_cases eq : a = i
    · subst a
      simp [total]
    · have ne : i ≠ a := Ne.symm eq
      rw [List.erase_cons_tail (by simp [eq])]
      simp only [total,List.map_cons,List.sum_cons]
      have rest := ih ((List.mem_cons.mp hi).resolve_left ne)
      unfold total at rest
      omega

theorem outside (xs : List Nat) (i j : Nat) (h : xs.Nodup) (hj : j ∈ xs.erase i) : j ≠ i :=
  (h.mem_erase_iff.mp hj).1

theorem lessDiagonal (xs : List Nat) (a b : Row) :
    total xs (fun i => a i * b i) ≤ total xs a * total xs b := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih =>
    change a i * b i + total xs (fun j => a j * b j) ≤ (a i + total xs a) * (b i + total xs b)
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_add]
    omega

theorem exclusion : Exclusion := by
  intro xs a b c nd
  let r := fun j => total xs fun k => if k = j then c j else a j * b k
  let diag := fun j => a j * b j
  have line (j : Nat) (hj : j ∈ xs) : r j + diag j = c j + a j * total xs b := by
    unfold r diag
    rw [pick xs _ j hj,pick xs b j hj,Nat.mul_add]
    have off := replace (xs.erase j) (fun k => if k = j then c j else a j * b k)
      (fun k => a j * b k) (fun k hk => by simp [outside xs j k nd hk])
    rw [off,times]
    simp
    omega
  have both := replace xs (fun j => r j + diag j) (fun j => c j + a j * total xs b) line
  rw [plus,plus,after] at both
  have bound : total xs diag ≤ total xs a * total xs b := lessDiagonal xs a b
  change total xs r = total xs c + (total xs a * total xs b - total xs diag)
  omega

end Zodiac.Marginal
