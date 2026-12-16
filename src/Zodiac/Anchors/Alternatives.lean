import Zodiac.Anchors.Outline
import Zodiac.Anchors.Examples
import Zodiac.Counting.Size

namespace Zodiac.Anchors

open Rotation Clues Interior Partial Counting

theorem materialize (x : Char) (hx : x ∈ second) (z : Char) (hz : z ∈ crosses) :
    ∃ k : Key Char, Cycling k ∧ Matches k exceptZ ∧ k 'E' = x ∧ k 'z' = z ∧
      mismatches k outline ≤ 1 ∧ mismatches k (later 13) ≤ 2 := by
  obtain ⟨ok,large⟩ := pairs x hx z hz
  obtain ⟨k,cyc,known,_⟩ := realize ok
  have sub : exceptZ ⊆ pairKey x z := by
    intro i hi
    have basic : exceptZ ⊆ [('0','O'),('N','M'),('K','T')] ++ inner (later 13) := by
      decide +kernel
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (basic hi))
  have marks : Matches k exceptZ := fun q hq => known _ (sub hq)
  refine ⟨k,cyc,marks,known ('E',x) (by simp [pairKey]),known ('z',z) (by simp [pairKey]),
    Nat.le_trans (cost marks _) (by decide +kernel),Nat.le_trans (cost known _) large⟩

theorem identify (w : Word) :
    Alternative w ↔ ∃ x ∈ second, ∃ z ∈ crosses, w = alternative x z := by
  constructor
  · rintro ⟨k,hk,hx,hz,rfl,small,m,hm,large⟩
    have fixed := missing hk small hm large
    exact ⟨_,possibleE hk fixed hx,_,excludes hk fixed 'z' (by decide +kernel) hz crosses
      (by decide +kernel),shown fixed⟩
  rintro ⟨x,hx,z,hz,rfl⟩
  obtain ⟨k,cyc,marks,e,h,s,l⟩ := materialize x hx z hz
  refine ⟨k,cyc,?_,?_,by rw [shown marks,e,h],s,later 13,by decide +kernel,l⟩
  · exact e.symm ▸ (by decide +kernel : second ⊆ alphabet) hx
  exact h.symm ▸ (by decide +kernel : crosses ⊆ alphabet) hz

theorem alternatives : Alternatives := by
  refine ⟨identify,?_⟩
  have batch (x : Char) (_ : x ∈ second) :
      Size (fun w => ∃ z ∈ crosses, w = alternative x z) 24 := by
    refine ⟨crosses.map (alternative x),ndMap (by decide +kernel) ?_,by simp [crosses],?_⟩
    · intro a _ b _ eq
      simpa [alternative] using eq
    intro w
    simp [eq_comm]
  have result := Size.constant (xs := second) (by decide +kernel)
    (fun x w => ∃ z ∈ crosses, w = alternative x z) batch (by
      rintro a _ b _ _ ⟨u,_,rfl⟩ ⟨v,_,eq⟩
      exact (List.cons.inj (List.cons.inj eq).2).1)
  exact result.transport fun w => (identify w).symm

end Zodiac.Anchors
