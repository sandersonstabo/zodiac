import Zodiac.Rotation.Walk

namespace Zodiac.Rotation

variable {α : Type} [DecidableEq α] {k : Key α}
variable {left right cycle : Word} {a b : Char} {next : Char → Char}

theorem twoExclusions : TwoExclusions := by
  intro α inst key valid nh
  constructor
  · intro nm
    have h := reduce valid (key 'N') ['N','M','['] (by simp [← nh, ← nm])
    obtain ⟨f, l, r⟩ := common_walk h
    change Walk f ['N','M','[','N','M'] at l
    change Walk f ['[','M'] at r
    exact (by decide : 'N' ≠ 'M') (l.2.2.1.symm.trans r.1)
  · intro nz
    have h := reduce valid (key 'N') ['N','z','['] (by simp [← nh, ← nz])
    obtain ⟨f, l, r⟩ := common_walk h
    change Walk f ['N','z','[','N'] at l
    change Walk f ['[','z'] at r
    exact (by decide : 'N' ≠ 'z') (l.2.2.1.symm.trans r.1)

theorem mem_fragment (frag : Fragment cycle left) (occurs : a ∈ left) : a ∈ cycle := by
  obtain ⟨_, part⟩ := frag
  obtain ⟨l, copies, mem⟩ := List.mem_flatten.mp (part.subset occurs)
  exact (List.mem_replicate.mp copies).2 ▸ mem

theorem absorbing (fixed : next a = a) (walk : Walk next (a :: left)) (occurs : b ∈ left) :
    b = a := by
  induction left with
  | nil => simp at occurs
  | cons c cs ih =>
    have eq : c = a := walk.1.symm.trans fixed
    subst c
    rcases List.mem_cons.mp occurs with rfl | h
    · rfl
    · exact ih walk.2 h

theorem fixed_cycle (seen : a ∈ cycle) (walk : Walk next (cycle ++ cycle))
    (fixed : next a = a) (other : b ∈ cycle) : b = a := by
  obtain ⟨before, after, split⟩ := List.mem_iff_append.mp seen
  have w : Walk next ((before ++ a :: after) ++ cycle) := by rw [← split]; exact walk
  rw [List.append_assoc, List.cons_append] at w
  exact absorbing fixed (walk_drop before w) (List.mem_append_right _ other)

theorem doubled (h : Common left right)
    (part : List.IsInfix [a,a] left ∨ List.IsInfix [a,a] right)
    (seen : b ∈ left ∨ b ∈ right) : b = a := by
  obtain ⟨cycle, unique, l, r⟩ := h
  obtain ⟨f, walks⟩ := repeated unique
  have member : a ∈ cycle := by
    rcases part with p | p
    · exact mem_fragment l (p.subset (by simp))
    · exact mem_fragment r (p.subset (by simp))
  have also : b ∈ cycle := seen.elim (mem_fragment l) (mem_fragment r)
  have double : Walk f [a,a] := by
    rcases part with p | p
    · obtain ⟨n, segment⟩ := l
      exact walk_segment (walks n) (p.trans segment)
    · obtain ⟨n, segment⟩ := r
      exact walk_segment (walks n) (p.trans segment)
  have twice : Walk f (cycle ++ cycle) := by
    simpa [copies, List.replicate_succ] using walks 2
  exact fixed_cycle member twice double.1 also

theorem exclude_other (valid : Cycling k) (same : k b = k a) (seen : b ∈ z13 ++ z32)
    (pair : List.IsInfix [a,a] (retain [a,b] z13) ∨ List.IsInfix [a,a] (retain [a,b] z32)) :
    b = a := by
  have common := reduce valid (k a) [a,b] (by simp [same])
  apply doubled common pair
  simpa [retain] using seen

set_option maxHeartbeats 2000000 in
theorem isolatedCircle : IsolatedCircle := by
  intro α inst key valid c seen same
  have check : ∀ b ∈ z13 ++ z32, List.IsInfix ['0','0'] (retain ['0',b] z13) := by
    decide +kernel
  exact exclude_other valid same seen (.inl (check c seen))

theorem separateKM (valid : Cycling k) : k 'K' ≠ k 'M' := by
  intro eq
  have impossible := exclude_other valid eq (by decide +kernel) (.inl (by decide +kernel))
  exact (by decide : 'K' ≠ 'M') impossible

set_option maxHeartbeats 2000000 in
theorem nCandidates (valid : Cycling k) (seen : a ∈ z13 ++ z32) (same : k a = k 'N') :
    a = 'N' ∨ a = 'z' ∨ a = 'K' ∨ a = 'M' ∨ a = '[' := by
  have check : ∀ b ∈ z13 ++ z32,
      b = 'z' ∨ b = 'K' ∨ b = 'M' ∨ b = '[' ∨ b = '0' ∨
        List.IsInfix ['N','N'] (retain ['N',b] z13) := by decide +kernel
  rcases check a seen with p | p | p | p | p | p
  · exact .inr (.inl p)
  · exact .inr (.inr (.inl p))
  · exact .inr (.inr (.inr (.inl p)))
  · exact .inr (.inr (.inr (.inr p)))
  · subst a
    exact False.elim ((by decide : 'N' ≠ '0') (isolatedCircle k valid 'N' (by decide +kernel) same.symm))
  · exact .inl (exclude_other valid same seen (.inl p))

theorem smallNClass : SmallNClass := by
  intro α inst key valid
  have unique : (z13 ++ z32).eraseDups.Nodup := by decide +kernel
  have noDup : (project key (key 'N') (z13 ++ z32).eraseDups).Nodup :=
    unique.sublist List.filter_sublist
  have cover : ∃ t : Word, t.length = 3 ∧ project key (key 'N') (z13 ++ z32).eraseDups ⊆ t := by
    by_cases hook : key 'N' = key '['
    · obtain ⟨m,z⟩ := twoExclusions key valid hook
      refine ⟨['N','K','['], rfl, ?_⟩
      intro c mem
      obtain ⟨inSigns, eq⟩ := List.mem_filter.mp mem
      have same := of_decide_eq_true eq
      rcases nCandidates valid (List.mem_eraseDups.mp inSigns) same with h | h | h | h | h <;>
        subst c <;> simp <;> grind
    · by_cases letter : key 'N' = key 'M'
      · have km := separateKM valid
        refine ⟨['N','z','M'], rfl, ?_⟩
        intro c mem
        obtain ⟨inSigns, eq⟩ := List.mem_filter.mp mem
        have same := of_decide_eq_true eq
        rcases nCandidates valid (List.mem_eraseDups.mp inSigns) same with h | h | h | h | h <;>
          subst c <;> simp <;> grind
      · refine ⟨['N','z','K'], rfl, ?_⟩
        intro c mem
        obtain ⟨inSigns, eq⟩ := List.mem_filter.mp mem
        have same := of_decide_eq_true eq
        rcases nCandidates valid (List.mem_eraseDups.mp inSigns) same with h | h | h | h | h <;>
          subst c <;> simp <;> grind
  obtain ⟨t, size, cover⟩ := cover
  exact size ▸ noDup.length_le_of_subset cover

end Zodiac.Rotation
