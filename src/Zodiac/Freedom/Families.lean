import Zodiac.Freedom.Construct
import Zodiac.Misprint.Continuation

namespace Zodiac.Freedom

open Rotation Misprint

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
set_option Elab.async false

def freeCopy (p : Placement) : Copy := fun i =>
  if i = 3 ∧ (p.2 = 11 ∨ p.2 = 12) then original (eSite p) else alpha p i

def freeKey (p : Placement) := assign p (freeCopy p)

theorem standard : ∀ p ∈ survivors, Valid p (freeCopy p) (freeKey p) 9 := by decide +kernel

theorem extraChecks : ∀ p ∈ survivors, (p.2 = 11 ∨ p.2 = 12) →
    test p (freeCopy p) (freeKey p) [1,3,8,eSite p] = true := by decide +kernel

theorem many : Many := by
  intro p hp
  have yes : p ∈ survivors := List.mem_filter.mpr ⟨includes (permitted hp),decide_eq_true hp⟩
  have inside : eSite p ∈ scenarios p := by unfold scenarios; split <;> simp
  have t := List.all_eq_true.mp (List.all_eq_true.mp check_1_3_8 p yes) _ inside
  have check : test p (freeCopy p) (freeKey p) [1,3,8,eSite p] = true := by
    by_cases move : p.2 = 11 ∨ p.2 = 12
    · exact extraChecks p yes move
    · have eq : freeCopy p = alpha p := by funext i; simp [freeCopy,move]
      rw [freeKey,eq]
      exact t
  obtain ⟨ok,held,perm⟩ := correct check
  exact familyOf ⟨ok,perm.length_eq⟩ held (standard p yes) (fun _ _ => trivial)

theorem phrase : ∀ r ∈ [15,16], Valid (r,23) (alpha (r,23)) (phraseKey (r,23)) 7 := by
  decide +kernel

theorem manyPhrases : ManyPhrases := by
  intro r hr
  have check : ∀ q ∈ [15,16], test (q,23) (alpha (q,23)) (phraseKey (q,23)) [1,3,8,40] = true :=
    by decide +kernel
  obtain ⟨ok,inside,perm⟩ := correct (check r hr)
  apply familyOf ⟨ok,perm.length_eq⟩ inside (phrase r hr)
  intro l still
  unfold You
  have data : You (alpha (r,23)) (phraseKey (r,23)) ∧ phraseKey (r,23) (alpha (r,23) 24) = 'D' := by
    simp at hr
    rcases hr with rfl|rfl <;> unfold You <;> decide +kernel
  obtain ⟨⟨a,b,c⟩,d⟩ := data
  rw [still _ (by rw [a];decide),still _ (by rw [b];decide),still _ (by rw [c];decide),
      still _ (by rw [d];decide)]
  exact ⟨⟨a,b,c⟩,d⟩

end Zodiac.Freedom
