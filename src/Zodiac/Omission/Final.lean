import Zodiac.Omission.Layouts

namespace Zodiac.Omission

open Rotation Runs Counting Window Inverse Terms Projection Amend
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 38000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

open Amend.Form

variable {u : Form} {q : Char}

theorem tailSpare (b : base pad extend k) (hit : both k) (endAt : finalFive extend k) :
    room pad k := by
  apply Classical.byContradiction
  intro gone
  have sub : ['C','H','G','M','V'] ⊆ [k 'K',k 'z',k 'M',k '['] := by
    intro c m
    have facts : ∀ c ∈ ['C','H','G','M','V'], c ∉ multiple ∧ c ≠ 'I' ∧
        (c = 'C' ∨ c = 'H' ∨ c ∈ lone pad ∧ c ≠ 'C') := by cases pad <;> decide +kernel
    obtain ⟨nt,ni,kind⟩ := facts _ m
    have seen : c ∈ signs.map k := by
      rcases kind with rfl|rfl|⟨one,ne⟩
      · exact hit.1
      · exact hit.2
      exact Classical.byContradiction fun no => gone ⟨_,one,ne,no⟩
    change c ∈ [k 'A',k 'N',k '0'] ++ [k 'K',k 'E',k 'z',k 'M',k '['] at seen
    have mem := (List.mem_append.mp seen).resolve_left (fun j => nt (firstThree b j))
    simpa [endAt.2.1,ni] using mem
  have nd : ['C','H','G','M','V'].Nodup := by decide +kernel
  exact (by decide +kernel : ¬5 ≤ 4) (nd.length_le_of_subset sub)

theorem fitS (b : base pad extend k) (d : openD extend k)
    (h : finalFive extend k) (f : u.far = false) (used : u.common.count 'S' = 2)
    (m : q ∈ lone pad) : (u.family k extend q 'S').count 'S' ≤ sharedSize pad 'S' := by
  have ok : q ≠ 'S' := fun eq => (uniqueIn m).2.1 (eq ▸ (by decide +kernel : 'S' ∈ long))
  have size : sharedSize pad 'S' = 4 := by cases pad <;> decide +kernel
  change (Form.allocated k extend ++ u.outside extend 'S' ++ u.common ++ [q]).count 'S' ≤ _
  rw [List.count_append,List.count_append,List.count_append,size,used,
    List.count_eq_zero_of_not_mem (by simp [Ne.symm ok] : 'S' ∉ [q])]
  cases extend
  · obtain ⟨a,_,n,_,zero,_⟩ := h
    have absent : 'S' ∉ (signs.map k).take (leadingCount false) := by
      change 'S' ∉ [k 'A',k 'N',k '0']
      rcases a with a|a <;> simp [a,n,zero]
    rw [Form.allocated,List.count_append,List.count_eq_zero_of_not_mem absent,outside,f]
    have nd := List.nodup_iff_count.mp b.1.2.1 'S'
    simp
    omega
  have lim : (Form.allocated k true).count 'S' ≤ 2 := usage b d _
  simp [outside]
  omega

theorem shifted (h : u.ready pad extend k q 0 0 true) (m : q ∈ lone pad)
    (v : finalFive extend k) (n : u.nine = k 'A') (f : u.far = false)
    (used : u.common.count 'S' = 2) :
    simultaneous pad extend (z13.map k) (u.assemble k extend q 'S') := by
  have ne : u.nine ≠ 'S' := by
    rw [n]
    rcases v.1 with a|a <;> rw [a] <;> decide +kernel
  apply simultaneousWith h ne (by decide +kernel)
  intro c
  by_cases eq : c = 'S'
  · exact eq.symm ▸ fitS h.1 h.2.1 v f used m
  obtain ⟨a,ok⟩ := find h.1
  apply Nat.le_trans _ (validFamily h ok c)
  have none : (u.outside extend 'S').count c = 0 := by
    exact List.count_eq_zero_of_not_mem (by cases extend <;> simp [outside,f,eq])
  simp only [family,List.count_append,none]
  omega

theorem placeEnd (b : base pad extend k) (d : openD extend k) (hit : both k)
    (v : finalFive extend k) :
    possible pad extend (z13.map k) angle lessC ∨ possible pad extend (z13.map k) angle lessH := by
  obtain ⟨q,m,_,no⟩ := tailSpare b hit v
  obtain ⟨u,good,n,f,used,read⟩ : ∃ u : Form, u.free (k 'A') 0 true ∧ u.nine = k 'A' ∧
      u.far = false ∧ u.common.count 'S' = 2 ∧ (u.assemble k extend q 'S' |>.drop 14 |>.take 7) = angle := by
    rcases v.1 with a|a
    · exact ⟨lastL,by rw [a];exact checkL,a.symm,rfl,rfl,rfl⟩
    · exact ⟨lastO,by rw [a];exact checkO,a.symm,rfl,rfl,rfl⟩
  have ready := fresh b d good m no (fun ne => (ne n).elim) (by simp) (by rw [f];simp)
  have s := shifted ready m v n f used
  have last : u.ending k extend 'S' = 'S' := by
    unfold Form.ending
    split
    · exact v.2.2.2.2.2 ‹_›
    simp [f]
  have e := v.2.1
  have cn := v.2.2.1
  have zero := v.2.2.2.2.1
  rcases v.2.2.2.1 with z|z
  · right
    refine ⟨_,14,26,s,⟨by decide +kernel,read⟩,⟨by decide +kernel,?_⟩,by decide +kernel⟩
    change [k 'E',k 'N',k 'z',k '0',u.ending k extend 'S'] = ['I','N','C','E','S']
    rw [e,cn,z,zero,last]
  left
  refine ⟨_,14,26,s,⟨by decide +kernel,read⟩,⟨by decide +kernel,?_⟩,by decide +kernel⟩
  change [k 'E',k 'N',k 'z',k '0',u.ending k extend 'S'] = ['I','N','H','E','S']
  rw [e,cn,z,zero,last]

end Zodiac.Omission
