import Zodiac.Omission.Cycle

namespace Zodiac.Omission

open Rotation Runs Counting Window Inverse Terms Projection Amend
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 38000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

def saturated (pad : Bool) (k : Key Char) := lone pad ⊆ signs.map k ∧ 'L' ∈ root k

theorem forcedSmall (b : base pad extend k) (d : openD extend k)
    (no : ¬ nearby pad extend (z13.map k)) (nh : 'H' ∉ signs.map k) : saturated pad k := by
  have n := noCMove b d no nh
  refine ⟨?_,Classical.byContradiction fun h => n (.inr (.inl h))⟩
  intro c hc
  by_cases eq : c = 'C'
  · rw [eq]
    exact forcedC b d no
  exact Classical.byContradiction fun miss => n (.inl ⟨c,hc,eq,miss⟩)

theorem tight (z : saturated pad k) : pad = false := by
  cases pad
  · rfl
  have nd : (lone true).Nodup := by decide +kernel
  have length := nd.length_le_of_subset z.1
  exact False.elim ((by decide +kernel : ¬9 ≤ 8) length)

theorem remaining (b : base pad extend k) (z : saturated pad k) (e : k 'E' = 'I') (c : k 'z' = 'C') :
    ∀ d ∈ [k 'K',k 'M',k '['], d ∉ multiple := by
  intro d hd m
  have sub : [d,'G','M','V'] ⊆ [k 'K',k 'M',k '['] := by
    apply List.cons_subset.mpr
    refine ⟨hd,?_⟩
    intro a ha
    have facts : ∀ a ∈ ['G','M','V'], a ∈ lone pad ∧ a ∉ multiple ∧ a ≠ 'I' ∧ a ≠ 'C' :=
      by cases pad <;> decide +kernel
    obtain ⟨one,nt,ni,nc⟩ := facts _ ha
    have seen := z.1 one
    change a ∈ [k 'A',k 'N',k '0'] ++ [k 'K',k 'E',k 'z',k 'M',k '['] at seen
    have mem := (List.mem_append.mp seen).resolve_left (fun j => nt (Form.firstThree b j))
    simpa [e,c,ni,nc] using mem
  have skip : d ∉ ['G','M','V'] :=
    (by decide +kernel : ∀ x ∈ multiple, x ∉ ['G','M','V']) _ m
  have nd : [d,'G','M','V'].Nodup := List.nodup_cons.mpr ⟨skip,by decide +kernel⟩
  exact (by decide +kernel : ¬4 ≤ 3) (nd.length_le_of_subset sub)

theorem forcedLate (b : base pad extend k) (d : openD extend k)
    (no : ¬ nearby pad extend (z13.map k)) (nh : 'H' ∉ signs.map k)
    (e : k 'E' = 'I') (n : k 'N' = 'N') (c : k 'z' = 'C') (zero : k '0' = 'E') :
    extend = true ∧ k 'K' ∉ long := by
  have z := forcedSmall b d no nh
  have away : k 'K' ∉ long := fun h => remaining b z e c _ (.head _) ((show long ⊆ multiple by decide +kernel) h)
  refine ⟨?_,away⟩
  apply Classical.byContradiction
  intro five
  apply no
  apply (fullRule _ _ _).mpr
  have kS : k 'K' ≠ 'S' := fun eq => away (eq ▸ (by decide +kernel : 'S' ∈ long))
  refine ⟨b,.inr ⟨d,.inr (.inr ⟨e,n,c,fun h => (five h).elim,kS,by rw [zero];decide +kernel,
    .inr (.inr ?_)⟩)⟩⟩
  have kL : 'L' ≠ k 'K' := fun eq => away (eq ▸ (by decide +kernel : 'L' ∈ long))
  have kO : 'O' ≠ k 'K' := fun eq => away (eq ▸ (by decide +kernel : 'O' ∈ long))
  have a := z.2
  change 'L' ∈ [k 'A',k 'N',k '0',k 'K',k 'E',k 'z'] at a
  simp [n,zero,e,c,kL] at a
  change 'O' ∉ [k 'A',k 'N',k '0',k 'K',k 'E',k 'z']
  simp [n,zero,e,c,kO,← a]

theorem haveMid (s : simultaneous pad extend (z13.map k) y) (a : position y angle r)
    (no : ¬ nearby pad extend (z13.map k)) (nh : 'H' ∉ signs.map k) (first : k 'A' = 'S') :
    mid k := by
  have b := Amend.active s
  have d := availableD s a
  have ne := noCMove b d no nh
  obtain ⟨l,w,rfl,f,g⟩ := s
  have ok := necessity w f g
  rw [agrees w.2.2.2] at ok
  obtain ⟨allSeen,seen⟩ := forcedSmall b d no nh
  refine ⟨first,nh,?_⟩
  intro hit
  change 'O' ∈ root k ++ [k 'M',k '['] at hit
  rcases List.mem_append.mp hit with o|last
  · apply ok.2.2
    refine ⟨allSeen,?_⟩
    intro c hc
    change c ∈ ['L','O','S'] at hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl
    · exact seen
    · exact o
    rw [← first]
    exact .head _
  simp at last
  rcases last with m|h
  · exact ne (.inr (.inr (.inl m.symm)))
  exact ne (.inr (.inr (.inr (.inl h.symm))))

end Zodiac.Omission
