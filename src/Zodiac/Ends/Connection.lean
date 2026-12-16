import Zodiac.Ends.Columns

namespace Zodiac.Ends

open Rotation

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem oldPrefix {x : Word} (h : project x.eraseDups before = incoming) (k : Nat) :
    ('E' ∈ x.take k → 'A' ∈ x.take k) ∧ ('M' ∈ x.take k → 'E' ∈ x.take k) := by
  let p := project (x.take k).eraseDups before
  let q := project ((x.drop k).removeAll (x.take k)).eraseDups before
  have eq : p ++ q = incoming := by
    conv at h => lhs; arg 1; arg 1; rw [←List.take_append_drop k x]
    rw [List.eraseDups_append,project,List.filter_append] at h
    exact h
  have claim : ∀ n ∈ List.range 7,
      let f := incoming.take n
      ('E' ∈ f → 'A' ∈ f) ∧ ('M' ∈ f → 'E' ∈ f) := by decide +kernel
  have le : p.length < 7 := by
    have t := congrArg List.length eq
    rw [List.length_append,show incoming.length = 6 by decide +kernel] at t
    omega
  have fact := claim _ (List.mem_range.mpr le)
  simp only [←eq,List.take_left] at fact
  have fromP (z : Char) (hz : z ∈ p) : z ∈ x.take k :=
    List.mem_eraseDups.mp (List.mem_filter.mp hz).1
  have toP (z : Char) (hz : z ∈ x.take k) (ho : before.contains z) : z ∈ p :=
    List.mem_filter.mpr ⟨List.mem_eraseDups.mpr hz,ho⟩
  exact ⟨fun e => fromP _ (fact.1 (toP _ e (by decide +kernel))),
    fun m => fromP _ (fact.2 (toP _ m (by decide +kernel)))⟩

theorem firstPair {x : Word} (h : 'A' ∈ x.take 1) (len : x.length = 13)
    (e : x.getD 1 ' ' = 'E') : x.eraseDups.take 2 = "AE".toList := by
  have one : x.take 1 = ['A'] := by
    cases x with
    | nil => contradiction
    | cons c cs => simpa [eq_comm] using h
  have t : x.take 2 = ['A','E'] := by
    rw [show 2 = 1+1 from rfl,List.take_succ_eq_append_getElem (by omega),one,getAt (by omega) e]
    rfl
  have ext := List.take_append_drop 2 x
  rw [t] at ext
  rw [←ext,List.cons_append,List.cons_append,List.nil_append,List.eraseDups_cons,
    List.filter_cons_of_pos (by decide +kernel),List.eraseDups_cons]
  rfl

theorem blocked (x : Word) (h : exactChain x) (r : Nat) (hr : r ∈ List.range 13) :
    ¬(sight x r (9,'M') ∧ sight x r (26,'E')) := by
  rintro ⟨m,e⟩
  have em : x.getD ((21+r)%13) ' ' = 'E' := eq_of_beq e
  have mm : x.getD ((6+r)%13) ' ' = 'M' := eq_of_beq m
  have len : x.length = 13 := h.1.length_eq
  have hi : (21+r)%13 < x.length := by rw [len]; omega
  have hj : (6+r)%13 < x.length := by rw [len]; omega
  have lhs := (oldPrefix h.2.1 ((21+r)%13+1)).1
  have rhs := (oldPrefix h.2.1 ((6+r)%13+1)).2
  rw [List.take_succ_eq_append_getElem hi,getAt hi em] at lhs
  rw [List.take_succ_eq_append_getElem hj,getAt hj mm] at rhs
  have a : 'A' ∈ x.take ((21+r)%13) := by simpa using lhs (by simp)
  have b : 'E' ∈ x.take ((6+r)%13) := by simpa using rhs (by simp)
  have cnt : x.count 'E' = 1 := (h.1.count_eq _).trans (by decide +kernel)
  have le : (21+r)%13 < (6+r)%13 := by
    apply Nat.lt_of_not_ge
    intro bad
    exact earlierThan hi em cnt ((List.take_sublist_take_left bad).subset b)
  have nz : (21+r)%13 ≠ 0 := by intro z; rw [z] at a; simp at a
  have rule : ∀ t ∈ List.range 13, (21+t)%13 ≠ 0 → (21+t)%13 < (6+t)%13 → t = 6 :=
    by decide +kernel
  obtain rfl := rule _ hr nz le
  have last := forced _ (inputOrder h.1) (firstPair a len em) h.2.2
  exact departure last h.2.1

theorem seenAll {x : Word} {r : Nat} (eq : 5 ≤ recovered x r) :
    ∀ p ∈ markedCells original, sight x r p = true := by
  have le : recovered x r ≤ 5 := List.length_filter_le _ (markedCells original)
  exact List.length_filter_eq_length_iff.mp
    (show ((markedCells original).filter (sight x r)).length = (markedCells original).length from
      Nat.le_antisymm le eq)

theorem connection : Connection := by
  refine ⟨blocked,?_,?_⟩
  · intro x h r hr
    apply Nat.le_of_not_gt
    intro high
    have all := seenAll high
    exact blocked _ h _ hr ⟨all _ (by decide +kernel),all _ (by decide +kernel)⟩
  · exact ⟨"A00ENz0NAMMK[".toList,by unfold exactChain; decide +kernel,
      by decide +kernel,8,by decide +kernel,by decide +kernel⟩

end Zodiac.Ends
