import Zodiac.Numbers.Statements
import Zodiac.Free.Quiet

namespace Zodiac.Numbers

open Free

def misses (p : Char × Char) :=
  (p.1 = 'O' ∧ p.2 ≠ 'S') ∨ (p.1 = '[' ∧ p.2 ≠ 'Y') ∨
  (p.1 ∈ ['9','J','|','#','k','R','T','G','X','6'] ∧ p.2 ∈ restricted ∧ (p.1 ≠ 'k' ∨ p.2 ≠ 'S'))

instance (p : Char × Char) : Decidable (misses p) := by unfold misses; infer_instance

def lower (xs : List (Char × Char)) := (xs.map fun p => if misses p then 1 else 0).sum

set_option maxRecDepth 8192
set_option maxHeartbeats 42000000

theorem fixedOS : ∀ r ∈ starts, ('O','S') ∈ marks r ∧ ('[','Y') ∈ marks r := by decide +kernel

theorem bound {r : Nat} {k : Key Char} (h : conforms k r) (xs : List (Char × Char))
    (ok : ∀ p ∈ xs, p.1 ∈ ['9','J','|','#','k','R','T','G','X','6'] → p.1 ∉ (marks r).map Prod.fst) :
    lower xs ≤ mismatches k xs := by
  obtain ⟨hr,_,matchKey,all,_⟩ := h
  obtain ⟨o,b⟩ := fixedOS r hr
  have ko : k 'O' = 'S' := matchKey _ o
  have kb : k '[' = 'Y' := matchKey _ b
  induction xs with
  | nil => exact Nat.le_refl _
  | cons p rest ih =>
    unfold lower mismatches at *
    simp only [List.map_cons,List.sum_cons]
    refine Nat.add_le_add ?_ (ih fun q hq => ok q (List.mem_cons_of_mem p hq))
    by_cases same : k p.1 = p.2
    · have good : ¬misses p := by
        rintro (⟨hp,bad⟩|⟨hp,bad⟩|⟨hp,mem,off⟩)
        · exact bad (same.symm.trans ((congrArg k hp).trans ko))
        · exact bad (same.symm.trans ((congrArg k hp).trans kb))
        · have inStock : ∀ c ∈ ['9','J','|','#','k','R','T','G','X','6'], c ∈ stock := by decide +kernel
          rcases all _ (inStock _ hp) (same.symm ▸ mem) with hit|⟨ks,eq,_⟩
          · exact ok p (by simp) hp (List.mem_map.mpr ⟨_,hit,rfl⟩)
          exact off.elim (fun ne => ne eq) (fun ne => ne (same.symm.trans ks))
      simp [good]
    simp [same]
    split <;> decide

def unused (r : Nat) (p : Char × Char) :=
  p.1 ∈ ['9','J','|','#','k','R','T','G','X','6'] → p.1 ∉ (marks r).map Prod.fst

instance (r : Nat) (p : Char × Char) : Decidable (unused r p) := by unfold unused; infer_instance

theorem small : ∀ r ∈ starts, ∀ a ∈ names, a.length ≤ 8 →
    (∀ p ∈ before 8 a, unused r p) ∧
    1 ≤ lower (before 8 a) ∧ (lower (before 8 a) ≤ 1 → a = "TWENTY") := by decide +kernel

theorem middle : ∀ r ∈ starts, ∀ b ∈ names, b.length ≤ r-15 →
    (∀ p ∈ before (r-1) b, unused r p) ∧
    (lower (before (r-1) b) = 0 → r = 20 ∧ b = "THREE") := by decide +kernel

end Zodiac.Numbers
