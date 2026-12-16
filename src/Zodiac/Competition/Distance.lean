import Zodiac.Competition.Cost

namespace Zodiac.Competition

open Rotation Clues Partial Covering

theorem capitals (a b c d e f g : Char) :
    phrase (a,b,c,d,e,f,g) ⊆ alphabet ↔
    a ∈ alphabet ∧ b ∈ alphabet ∧ c ∈ alphabet ∧ d ∈ alphabet ∧ e ∈ alphabet ∧ f ∈ alphabet ∧ g ∈ alphabet := by
  simp only [phrase,List.cons_subset,List.nil_subset,and_true,
    show 'N' ∈ alphabet by decide +kernel,show 'O' ∈ alphabet by decide +kernel,
    show 'T' ∈ alphabet by decide +kernel,show 'M' ∈ alphabet by decide +kernel,
    show 'A' ∈ alphabet by decide +kernel,true_and]

theorem extension (frozen : Bool) {b d f g : Char} (hb : b ∈ alphabet) (hd : d ∈ alphabet)
    (hg : g ∈ alphabet) : available frozen (template frozen b d f g) := by
  refine ⟨?_,?_,(1,13),by decide +kernel,?_⟩
  · intro i _
    unfold template
    split <;> first | assumption | decide +kernel | skip
    unfold picked
    split
    · exact hd
    decide +kernel
  · intro h
    subst frozen
    have shape : Anchors.outline = [('A','A'),('N','M'),('z','N'),('0','O'),('K','T'),('0','O'),('M','N'),('0','O'),('N','M'),('A','A'),('M','N')] :=
      by decide +kernel
    rw [shape]
    simp [Matches,template,picked]
  have units : pins (1,13) = [('C','R'),('9','A'),('J','D'),('|','I'),('#','A'),('O','N'),('k','S'),
      ('?','I'),('O','N'),('R','C'),('T','H'),('G','E'),('X','S')] := by decide +kernel
  rw [units]
  simp [Matches,template]

theorem close (frozen : Bool) (a b c d e f g : Char) :
    charges (template frozen b d f g) (a,b,c,d,e,f,g) = closest frozen (a,b,c,d,e,f,g) := by
  rw [folded,closest]
  by_cases same : frozen = false ∧ d = f
  · obtain ⟨rfl,rfl⟩ := same
    simp [template,picked,tick,triple,eq_comm]
    omega
  simp [template,picked,tick,triple,same,eq_comm]
  omega

theorem distance : Distance := by
  intro frozen v valid n
  constructor
  · rintro ⟨k,h,cost⟩
    exact Nat.le_trans (lower h.2.1 v) cost
  obtain ⟨a,b,c,d,e,f,g⟩ := v
  obtain ⟨_,hb,_,hd,_,_,hg⟩ := (capitals ..).mp valid
  intro le
  exact ⟨_,extension (f := f) frozen hb hd hg,(close frozen a b c d e f g).symm ▸ le⟩

end Zodiac.Competition
