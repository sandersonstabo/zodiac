import Zodiac.Multiplicity.Letters
import Zodiac.Freedom.Reassign

namespace Zodiac.Multiplicity

open Rotation Partial

def Part (s : Word) (k : Key Char) :=
  z13 ⊆ s ∧ Upper k s ∧ ∀ a, Common (project k a z13) (project k a (retain s z32))

def change (k : Key Char) (i a : Char) : Key Char := fun j => if j = i then a else k j

variable {s : Word} {k : Key Char} {i a : Char}

theorem kept (missing : i ∉ s) (k : Key Char) (a : Char) :
    ∀ j ∈ s, change k i a j = k j := by
  intro j h
  have ne : j ≠ i := fun e => missing (e ▸ h)
  simp [change,ne]

theorem unchanged (h : Part s k) (missing : i ∉ s) (a b : Char) :
    project (change k i a) b z13 = project k b z13 := by
  apply List.filter_congr
  intro j hj
  rw [kept missing _ _ j (h.1 hj)]

theorem advance (h : Part s k) (missing : i ∉ s) (upper : a ∈ alphabet)
    (added : Common (project k a z13) (project (change k i a) a (retain (i::s) z32))) :
    Part (i::s) (change k i a) := by
  refine ⟨fun _ hj => List.mem_cons_of_mem _ (h.1 hj),?_,?_⟩
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | old
    · simpa [change] using upper
    rw [kept missing _ _ _ old]
    exact h.2.1 _ old
  intro b
  rw [unchanged h missing]
  by_cases same : b = a
  · subst b
    exact added
  have before : project (change k i a) b (retain (i::s) z32) = project k b (retain s z32) := by
    unfold project retain
    rw [List.filter_filter,List.filter_filter]
    apply List.filter_congr
    intro j _
    by_cases e : j = i
    · subst j
      simp [change,Ne.symm same,missing]
    simp [change,e]
  rw [before]
  exact h.2.2 b

theorem simple (h : Part s k) (missing : i ∉ s) (kind : i ∈ repeats) (safe : Fresh s k a) :
    Part (i::s) (change k i a) := by
  apply advance h missing safe.1
  have left : project k a z13 = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c hc
    simp [safe.2 c (h.1 hc)]
  have right : project (change k i a) a (retain (i::s) z32) = retain [i] z32 := by
    unfold project retain
    rw [List.filter_filter]
    apply List.filter_congr
    intro j _
    by_cases eq : j = i
    · simp [eq,change]
    by_cases mem : j ∈ s
    · simp [eq,change,safe.2 j mem]
    simp [eq,mem]
  rw [left,right]
  have test : ∀ c ∈ repeats, List.IsInfix (retain [c] z32) (copies [c] 2) := by decide +kernel
  exact ⟨[i],by simp,⟨0,List.nil_infix⟩,⟨2,test _ kind⟩⟩

theorem flexible (h : Part s k) (missing : i ∉ s) (kind : i ∉ repeats) (safe : a ∈ colors k) :
    Part (i::s) (change k i a) := by
  obtain ⟨upper,short,no⟩ := colorSafe safe
  apply advance h missing upper
  apply Freedom.shortCommon short
  let singles := z32.filter fun j => !repeats.contains j
  have nd : singles.Nodup := by decide +kernel
  let condition := fun j => (i::s).contains j && decide (change k i a j = a)
  have eq : project (change k i a) a (retain (i::s) z32) = singles.filter condition := by
    unfold project retain singles
    rw [List.filter_filter,List.filter_filter]
    apply List.filter_congr
    intro j _
    by_cases occurs : j ∈ repeats
    · have ne : j ≠ i := fun e => kind (e ▸ occurs)
      simp [condition,occurs,change,ne,no _ occurs]
    simp [condition,occurs,Bool.and_comm]
  rw [eq]
  exact List.filter_sublist.nodup nd

end Zodiac.Multiplicity
