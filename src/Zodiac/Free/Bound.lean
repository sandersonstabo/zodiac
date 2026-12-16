import Zodiac.Free.Extra

namespace Zodiac.Free

open Rotation Clues Partial Covering Turns Only

theorem support {w : Schedule} {r : Nat} (h : holds w (r,9))
    {c : Char} (mem : c ∈ stock) (s : w.key c = 'S') :
    (c,'S') ∈ marks r ∨ c = 'k' ∧ w.key 'k' = 'S' := by
  have old := (measured h).2 (enter h.1.1 mem s)
  have eq := (List.mem_filter.mp (List.mem_eraseDups.mp old)).2
  rcases of_decide_eq_true eq with pin|⟨_,same,valid⟩
  · exact Or.inl pin
  exact Or.inr ⟨same,beq_iff_eq.mp valid⟩

theorem finalK {w : Schedule} (h : holds w (20,9)) : w.key 'k' ≠ 'S' := by
  intro hk
  have canon : project w.key 'S' z32 = z32.filter (mask 20 true 'S') := by
    apply List.filter_congr
    intro c hc
    unfold mask
    congr 1
    apply propext
    constructor
    · intro key
      rcases support h (List.mem_append_right _ hc) key with p|⟨e,_⟩
      · exact Or.inl p
      exact Or.inr ⟨rfl,e,rfl⟩
    rintro (pin|⟨_,rfl,_⟩)
    · exact (base h).2 (c,'S') pin
    exact hk
  have pattern : z32.filter (mask 20 true 'S') = ['C','O','k','O','C'] := by decide +kernel
  have cost := (tight _ _ h).2.2.2.2.2.2.1
  have len := (measured h).1
  rw [ite_eq_left hk] at len
  simp only [skips,canon,pattern,gaps,List.sum_cons,List.sum_nil] at cost
  have both := twice (wheel w 'S') 'C' 'O'
  have mid := twice (wheel w 'S') 'O' 'k'
  omega

theorem reserveAll {w : Schedule} {r : Nat} (h : holds w (r,9)) :
    ∀ c ∈ stock, reserve r c (w.key c) := by
  intro c mem a
  by_cases s : w.key c = 'S'
  · rw [s]
    rcases support h mem s with pin|⟨same,k⟩
    · exact Or.inl pin
    exact Or.inr ⟨rfl,same,fun e => finalK (e ▸ h) k⟩
  have ha : w.key c ∈ limited := by
    simp only [limited,restricted,List.mem_cons,List.not_mem_nil,or_false] at a ⊢
    grind
  have old := (small h ha).2 (enter h.1.1 mem rfl)
  exact Or.inl (of_decide_eq_true (List.mem_filter.mp (List.mem_eraseDups.mp old)).2)

end Zodiac.Free
