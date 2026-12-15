import Zodiac.Slots.Phase

namespace Zodiac.Slots

open Rotation

theorem covers {c w : Word} {p : Nat} (hc : 0 < c.length)
    (t : Periodic c w p) (hw : c.length ≤ w.length) : c ⊆ w := by
  intro a ha
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp ha
  let i := (c.length - p%c.length + j)%c.length
  have bound : i < w.length := Nat.lt_of_lt_of_le (Nat.mod_lt _ hc) hw
  have pos : (p+i)%c.length = j := by
    unfold i
    have hp := Nat.mod_lt p hc
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod p c.length, ← Nat.add_assoc,
      Nat.add_sub_of_le (Nat.le_of_lt hp), Nat.add_mod_left, Nat.mod_eq_of_lt hj]
  exact List.mem_iff_getElem.mpr ⟨i,bound,by
    rw [← markAt bound,t _ bound,pos,markAt hj,eq]⟩

theorem shortWord {c w : Word} {p : Nat} (nd : c.Nodup)
    (t : Periodic c w p) (hw : w.length ≤ c.length) : w.Nodup := by
  rw [List.nodup_iff_eq_of_getElem_eq]
  intro i j hi hj eq
  have hc : 0 < c.length := by omega
  rw [← markAt hi, ← markAt hj, t _ hi, t _ hj, markAt (Nat.mod_lt _ hc),
    markAt (Nat.mod_lt _ hc)] at eq
  have same := cancelShift (nd.getElem_inj.mp eq)
  rwa [Nat.mod_eq_of_lt (by omega : i < c.length), Nat.mod_eq_of_lt (by omega : j < c.length)] at same

theorem incomplete : Incomplete := by
  rintro x y ⟨c,nd,left,right⟩ a present absent
  have seen := mem_fragment left present
  have hc : 0 < c.length := by
    obtain ⟨i,hi,_⟩ := List.mem_iff_getElem.mp seen
    omega
  obtain ⟨p,_,step⟩ := phaseOf hc right
  apply shortWord nd step
  have small : ¬c.length ≤ y.length := fun large => absent (covers hc step large seen)
  omega

end Zodiac.Slots
