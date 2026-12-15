import Zodiac.Interior.Scope
import Zodiac.Interior.Cover

namespace Zodiac.Interior

open Rotation Capacities Alphabet

def index (a : Char) : Letter := ⟨alphabet.idxOf a % 26, Nat.mod_lt _ (by decide)⟩

theorem decode : ∀ i, index (letter i) = i := by decide +kernel
theorem encode : ∀ a ∈ Partial.alphabet, letter (index a) = a := by decide +kernel
theorem uppercase : ∀ i, letter i ∈ Partial.alphabet := by decide +kernel

theorem letter_eq (a b : Letter) : letter a = letter b ↔ a = b := by
  constructor
  · intro h
    simpa only [decode] using congrArg index h
  exact congrArg letter

theorem projected (k : Key Letter) (a : Letter) :
    project (letter ∘ k) (letter a) z13 = project k a z13 := by
  apply List.filter_congr
  intro x _
  simp [letter_eq]

theorem expanded (k : Key Letter) : Extendable (letter ∘ k) ↔ Extendable k := by
  rw [extends_over (pool := Partial.alphabet) (by decide +kernel) (by decide +kernel),extension k]
  have triples : ObeysTriples (letter ∘ k) ↔ ObeysTriples k := by
    simp [ObeysTriples,letter_eq]
  rw [triples]
  apply and_congr_left'
  constructor
  · intro ok a
    rw [← projected k a]
    exact ok _
  intro ok a
  by_cases seen : ∃ i, letter i = a
  · obtain ⟨i,rfl⟩ := seen
    rw [projected]
    exact ok _
  have empty : project (letter ∘ k) a z13 = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j _
    simp [show letter (k j) ≠ a from fun e => seen ⟨_,e⟩]
  rw [empty]
  exact ⟨[],by simp,0,[],[],rfl⟩

theorem repeats : ∀ j ∈ z13, 1 < z13.count j ↔ j ∈ repeated := by decide +kernel

theorem occurs (k : Key Letter) (j : Char) :
    closed (classOf k j) = true ↔ ∃ i ∈ repeated, k i = k j := by
  change closed (group k (k j)) = true ↔ _
  rw [closed,List.any_eq_true]
  constructor
  · rintro ⟨i,hi,again⟩
    have b := mem_group.mp hi
    exact ⟨i,(repeats i b.1).mp (of_decide_eq_true again),b.2⟩
  rintro ⟨i,hi,eq⟩
  have old : i ∈ z13 := (show repeated ⊆ z13 by decide +kernel) hi
  exact ⟨i,mem_group.mpr ⟨old,eq⟩,decide_eq_true ((repeats i old).mpr hi)⟩

theorem excluded (k : Key Letter) : Limits (.excluding labels) k ↔ Free (letter ∘ k) := by
  simp only [Limits,accepts,Bool.or_eq_true]
  constructor
  · intro good j hj
    have old : j ∈ z13 := (show repeated ⊆ z13 by decide +kernel) hj
    have yes := (occurs k j).mpr ⟨j,hj,rfl⟩
    simpa using (good j old).resolve_left (by simp [yes])
  intro free j _
  by_cases seen : closed (classOf k j) = true
  · obtain ⟨i,hi,e⟩ := (occurs k j).mp seen
    right
    rw [← e]
    simpa using free i hi
  left
  simpa using seen

end Zodiac.Interior
