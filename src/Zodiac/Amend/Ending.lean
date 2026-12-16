import Zodiac.Amend.LetterC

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

theorem firstThree (b : base pad extend k) : [k 'A',k 'N',k '0'] ⊆ multiple :=
  List.Subset.trans (show (signs.map k).take 3 ⊆ (signs.map k).take (leadingCount extend)
    from List.take_subset_take_left _ (by cases extend <;> decide +kernel)) b.1.2.2.2

theorem noS (l : lateH pad extend k) (n : 'S' ≠ k 'A') : 'S' ∉ root k := by
  obtain ⟨e,i,z,_,ks,ns,_⟩ := l
  change 'S' ∉ [k 'A',k 'N',k '0',k 'K',k 'E',k 'z']
  simp [e,i,z,n,Ne.symm ns,Ne.symm ks]

theorem hiddenZero (b : base pad extend k) (l : lateH pad extend k) (gone : ¬ room pad k)
    (m : q ∈ long) : hidden k q = 0 := by
  have sub : ['G','M','V'] ⊆ [k 'K',k 'M',k '['] := by
    intro x hx
    have facts : ∀ x ∈ ['G','M','V'], x ∈ lone pad ∧ x ≠ 'C' ∧ x ∉ multiple ∧ x ≠ 'I' :=
      by cases pad <;> decide +kernel
    obtain ⟨mx,nc,nt,ni⟩ := facts _ hx
    have seen : x ∈ signs.map k := Classical.byContradiction fun no => gone ⟨_,mx,nc,no⟩
    change x ∈ [k 'A',k 'N',k '0'] ++ [k 'K',k 'E',k 'z',k 'M',k '['] at seen
    have tail := (List.mem_append.mp seen).resolve_left (fun j => nt (firstThree b j))
    simpa [l.1,l.2.2.1,ni,nc] using tail
  have miss : ∀ a ∈ long, a ∉ ['G','M','V'] := by decide +kernel
  have no : q ∉ [k 'K',k 'M',k '['] := by
    intro hit
    have nd : [q,'G','M','V'].Nodup := List.nodup_cons.mpr ⟨miss _ m,by decide +kernel⟩
    exact (by decide +kernel : ¬4 ≤ 3) (nd.length_le_of_subset (List.cons_subset.mpr ⟨hit,sub⟩))
  simp at no
  simp [hidden,Ne.symm no.2.2,Ne.symm no.2.1]

theorem lastUnit (b : base pad extend k) (l : lateH pad extend k)
    (h : u.ready pad extend k q i₁ i₂ true) (n : u.nine = 'S') (f : u.far = true)
    (part : ∀ d, ((u.assemble k extend q d).drop 14).take 7 = angle) (len : (u.segment k q).length = 25) :
    replaceAt pad extend false 3 (z13.map k) := by
  have zero : k '0' ∈ multiple := firstThree b (by simp)
  have sub : multiple ⊆ Partial.alphabet := by decide +kernel
  have nh : k '0' ≠ 'H' := fun eq => (by decide +kernel : 'H' ∉ multiple) (eq ▸ zero)
  apply complete (i := 3) (t := 26) (r := 14) (b := k '0') h
    (by decide +kernel) (sub zero) nh (by decide +kernel)
  intro d
  refine ⟨⟨by decide +kernel,?_⟩,⟨by rw [List.length_set];decide +kernel,?_⟩⟩
  · exact part d
  have last : u.ending k extend d = 'E' := by
    unfold ending
    simp only [f, ↓reduceIte]
    split
    · exact l.2.2.2.1 ‹_›
    rfl
  unfold assemble
  rw [List.append_assoc,List.append_assoc,show 26 = (u.segment k q).length + 1 by omega,
    ← List.drop_drop,List.drop_left]
  change [k 'E',k 'N',k 'z',k '0',u.ending k extend d,u.nine] =
    ['I','N','C',k '0','E','S']
  rw [l.1,l.2.1,l.2.2.1,last,n]

end Form

end Zodiac.Amend
