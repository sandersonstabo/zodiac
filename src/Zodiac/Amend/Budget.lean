import Zodiac.Amend.Conditions

namespace Zodiac.Amend

open Rotation Runs Counting Window Inverse Terms Projection
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 58000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

namespace Form

variable {u : Form} {q d : Char} {i₁ i₂ : Nat} {hasH : Bool}

theorem poolFacts (pad : Bool) : distinctPool ⊆ useBoth pad ∧
    ∀ c ∈ distinctPool, c ∉ multiple ∧ c ∉ lone pad ∧ c ∉ long ∧ c ≠ 'H' := by
  cases pad <;> decide +kernel

theorem find (b : base pad extend k) : ∃ d, reserve k d := by
  apply Classical.byContradiction
  intro bad
  have sub : distinctPool ⊆ (signs.map k).drop (leadingCount extend) := by
    intro c hc
    have seen : c ∈ signs.map k := Classical.byContradiction fun no => bad ⟨_,hc,no⟩
    rw [← List.take_append_drop (leadingCount extend) (signs.map k),List.mem_append] at seen
    exact seen.resolve_left fun m => (poolFacts pad).2 c hc |>.1 (b.1.2.2.2 m)
  have lim := (by decide +kernel : distinctPool.Nodup).length_le_of_subset sub
  rw [List.length_drop,b.1.1] at lim
  cases extend <;> revert lim <;> decide +kernel

def allocated (k : Key Char) (extend : Bool) :=
  signs.map k ++ (signs.map k).take (leadingCount extend)

def prior (u : Form) (k : Key Char) (extend : Bool) (d : Char) :=
  allocated k extend ++ u.outside extend d

theorem countRoot (k : Key Char) (no : a ∉ root k) :
    (signs.map k).count a = hidden k a := by
  have eq : signs.map k = root k ++ [k 'M',k '['] := rfl
  rw [eq,List.count_append,List.count_eq_zero_of_not_mem no,Nat.zero_add]
  exact (List.Perm.swap _ _ _).count_eq _

theorem afterRoot (k : Key Char) (no : a ∉ root k) (extend : Bool) :
    (allocated k extend).count a = hidden k a := by
  have sub : (signs.map k).take (leadingCount extend) ⊆ root k := by
    apply List.take_subset_take_left
    cases extend <;> decide +kernel
  rw [allocated,List.count_append,List.count_eq_zero_of_not_mem (fun h => no (sub h)),
    countRoot k no,Nat.add_zero]

theorem usage (b : base pad extend k) (nd : openD extend k) (a : Char) :
    (allocated k extend).count a ≤ budgetFor a := by
  have nd1 := b.1.2.1
  have nd2 := (List.take_sublist (leadingCount extend) (signs.map k)).nodup nd1
  rw [allocated,List.count_append,nd1.count,nd2.count,budgetFor]
  by_cases h : a ∈ (signs.map k).take (leadingCount extend)
  · have ok := b.1.2.2.2 h
    have ne : a ≠ 'D' := by rintro rfl; exact nd h
    simp [ok,ne,h,List.take_subset _ _ h]
  simp [h]
  split <;> split <;> omega

theorem sound (b : base pad extend k) (a : Char) :
    (allocated k extend).count a ≤ sharedSize pad a := by
  have nd1 := b.1.2.1
  have nd2 := (List.take_sublist (leadingCount extend) (signs.map k)).nodup nd1
  rw [allocated,List.count_append,nd1.count,nd2.count,sharedSize]
  by_cases h : a ∈ (signs.map k).take (leadingCount extend)
  · have m := List.take_subset _ _ h
    have cond := (allowed pad a ((roomCommon pad).2.2.2.1 (b.1.2.2.1 m))).2.1.mp (b.1.2.2.2 h)
    simp [h,m,Nat.le_min]
    exact cond
  simp only [ite_eq_right h,Nat.add_zero]
  split
  · next m =>
      have yes := b.1.2.2.1 m
      have cond := (allowed pad a ((roomCommon pad).2.2.2.1 yes)).1.mp yes
      exact Nat.le_min.mpr cond
  exact Nat.zero_le _

theorem external (b : base pad extend k) (z : reserve k d) (a : Char) :
    (u.prior k extend d).count a ≤ sharedSize pad a := by
  rw [prior,List.count_append]
  have ok := sound b a
  cases extend
  case true => simp [outside,ok]
  by_cases far : u.far = true
  · by_cases e : a = 'E'
    · subst a
      have one := List.nodup_iff_count.mp b.1.2.1 'E'
      have two := List.nodup_iff_count.mp ((List.take_sublist (leadingCount false) _).nodup b.1.2.1) 'E'
      have three : 3 ≤ sharedSize pad 'E' := by cases pad <;> decide +kernel
      rw [allocated,List.count_append]
      simp [outside,far]
      omega
    simpa [outside,far,Ne.symm e] using ok
  by_cases e : a = d
  · subst a
    have m := (poolFacts pad).1 z.1
    have avail := (allowed pad d ((roomCommon pad).2.2.2.1 m)).1.mp m
    have zero : d ∉ (signs.map k).take (leadingCount false) := fun h => z.2 (List.take_subset _ _ h)
    simp [outside,far,allocated,List.count_eq_zero_of_not_mem z.2,
      List.count_eq_zero_of_not_mem zero,sharedSize]
    exact Nat.le_min.mpr avail
  simpa [outside,far,Ne.symm e] using ok

end Form

end Zodiac.Amend
