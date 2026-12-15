import Zodiac.Alignment.Statements

namespace Zodiac.Alignment

def anchors (b : Pattern) : List Bool := [b.2.1,b.2.2.2.1,b.2.2.2.2]

def share (u v : Pattern) : Prop :=
  (u.2.1 = true ∧ v.2.1 = true) ∨
  (u.2.2.2.1 = true ∧ v.2.2.2.1 = true) ∨
  (u.2.2.2.2 = true ∧ v.2.2.2.2 = true)

theorem two_anchors (q : Quality) (b : Pattern)
    (h : threshold q ≤ (elements b).count true) :
    2 ≤ (anchors b).count true := by
  have lower : 4 ≤ threshold q := by cases q <;> decide
  obtain ⟨a,e,m,k,z⟩ := b
  cases a <;> cases m <;> simp [anchors, elements, List.count_cons] at * <;> omega

theorem anchor_in_common (u v : Pattern) (a : 2 ≤ (anchors u).count true)
    (b : 2 ≤ (anchors v).count true) : share u v := by
  obtain ⟨_,e,_,k,z⟩ := u
  obtain ⟨_,f,_,l,w⟩ := v
  cases e <;> cases k <;> cases z <;> cases f <;> cases l <;> cases w <;>
    simp [anchors,share] at *

theorem fixed (c : Char) (h : c = 'E' ∨ c = '[' ∨ c = 'z') (i j : Shift)
    (a : shortSign i = c) (b : shortSign j = c) : i = j := by
  have facts : ∀ i j : Shift,
      (shortSign i = 'E' → shortSign j = 'E' → i = j) ∧
      (shortSign i = '[' → shortSign j = '[' → i = j) ∧
      (shortSign i = 'z' → shortSign j = 'z' → i = j) := by decide +kernel
  rcases h with rfl|rfl|rfl
  · exact (facts i j).1 a b
  · exact (facts i j).2.1 a b
  · exact (facts i j).2.2 a b

theorem agree {r t : Shift} {s : Slot} {c : Char} (h : c = 'E' ∨ c = '[' ∨ c = 'z')
    (a : exactAt r c s = true) (b : exactAt t c s = true) : r = t := by
  have eq := fixed c h _ _ (beq_iff_eq.mp a) (beq_iff_eq.mp b)
  have val := congrArg Fin.val eq
  simp only [Fin.ofNat, Nat.add_zero] at val
  have quot : (s.val + r.val) / 13 = (s.val + t.val) / 13 := by
    apply Classical.byContradiction
    intro ne
    omega
  apply Fin.ext
  omega

theorem uniqueShift : UniqueShift := by
  intro q t p r s a b
  have u := two_anchors q _ a.2.1
  have v := two_anchors t _ b.2.1
  rcases anchor_in_common _ _ u v with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
  · exact agree (s := p.2.1) (Or.inl rfl) x y
  · exact agree (s := p.2.2.2.1) (Or.inr (Or.inl rfl)) x y
  · exact agree (s := p.2.2.2.2) (Or.inr (Or.inr rfl)) x y

theorem observation : Observation := by
  have h : Accept .close 6 observed := by unfold Accept; decide +kernel
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact fun r => ⟨fun a => uniqueShift _ _ _ r 6 a h, fun e => e.symm ▸ h⟩
  · intro r a
    have eq := uniqueShift _ _ _ r 6 a h
    subst r
    exact (by unfold Accept; decide +kernel : ¬ Accept .perfect 6 observed) a

end Zodiac.Alignment
