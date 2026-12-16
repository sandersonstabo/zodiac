import Zodiac.Emission.Alphabet
import Zodiac.Distance.Labels

namespace Zodiac.Emission

open Rotation Distance Counting

theorem assignCount (pool s : Word) (h : pool.Nodup) (good : s.eraseDups.Nodup) :
    Size (assigns pool s) (falling pool.length s.eraseDups.length) := by
  apply Orders.transport (s := s.eraseDups) _ _ _ (labelings s.eraseDups pool good h)
  exact ⟨fun _ => List.mem_eraseDups.mp, fun _ => List.mem_eraseDups.mpr⟩

theorem bothCounts {α β : Type} {P : α → Prop} {Q : β → Prop} {m n : Nat}
    (p : Size P m) (q : Size Q n) :
    Size (fun z : α × β => P z.1 ∧ Q z.2) (m*n) := by
  obtain ⟨a,na,rfl,ha⟩ := p
  let B := fun (i : α) (z : α × β) => ∃ y, Q y ∧ (i,y) = z
  have parts : ∀ i ∈ a, Size (B i) n := by
    exact fun i _ => q.image (fun y => (i,y)) (by simp)
  have count := Size.constant na B parts (by
    rintro i _ j _ z ⟨y,_,rfl⟩ ⟨w,_,eq⟩
    exact (Prod.mk.inj eq).1.symm)
  apply count.transport
  intro z
  constructor
  · rintro ⟨i,hi,t,hq,rfl⟩
    exact ⟨(ha _).mp hi,hq⟩
  · exact fun h => ⟨z.1,(ha _).mpr h.1,z.2,h.2,rfl⟩

theorem cardinalities : Cardinalities := by
  intro pool h
  have a : Size (assigns pool z13) (falling pool.length 8) :=
    assignCount pool z13 h (by decide +kernel)
  have b : Size (assigns pool z32) (falling pool.length 29) :=
    assignCount pool z32 h (by decide +kernel)
  exact ⟨a,b,assignCount pool (z13 ++ z32) h (by decide +kernel),bothCounts a b⟩

theorem positive (m k : Nat) (h : k ≤ m) : 0 < falling m k := by
  induction k generalizing m with
  | zero => simp [falling]
  | succ k ih => exact Nat.mul_pos (by omega) (ih (m-1) (by omega))

theorem rearrange (a b c u v : Nat) : c * u * v * (a * b) = u * v * a * b * c := by
  ac_rfl

theorem tie : Tie := by
  intro m h
  change falling m 32 * m ^ z13.length * m ^ z32.length * (falling m 8 * falling m 29) =
      m ^ (z13 ++ z32).length * falling m 8 * falling m 29 * falling m 32 ∧ 0 < _
  constructor
  · rw [List.length_append,Nat.pow_add]
    exact rearrange _ _ _ _ _
  · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega))
      (positive m 8 (by omega))) (positive m 29 (by omega))) (positive m 32 h)

theorem split (m k r : Nat) : falling m (k+r) = falling m k * falling (m-k) r := by
  induction k generalizing m with
  | zero => simp [falling]
  | succ k ih =>
    rw [Nat.succ_add,falling,falling,ih, Nat.mul_assoc]
    rw [show m - 1 - k = m - (k+1) by omega]

theorem specificAlignment : SpecificAlignment := by
  intro m _
  exact ⟨split m 29 3,split m 5 3⟩

end Zodiac.Emission
