import Zodiac.Inverse.Statements

namespace Zodiac.Inverse

open Rotation Runs Counting Window

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {a : Char} {i j n : Nat}

open Slots

theorem fromPeriod {q : Nat} (nd : w.Nodup) (period : Periodic w v q)
    (pos : 0 < w.length) (few : sparse v) : steps v w.length := by
  intro i j hi hj lt eq
  rw [← markAt hi, ← markAt hj, period i hi, period j hj, markAt (Nat.mod_lt _ pos),
    markAt (Nat.mod_lt _ pos)] at eq
  have same := cancelShift (nd.getElem_inj.mp eq)
  have le : i+w.length ≤ j := by
    have plus : (i+0) % w.length = (i+(j-i)) % w.length := by
      rw [Nat.add_zero, Nat.add_sub_of_le (by omega : i ≤ j)]
      exact same
    have h := cancelShift plus
    apply Nat.le_of_not_gt
    intro bad
    rw [Nat.mod_eq_of_lt pos, Nat.mod_eq_of_lt (by omega : j-i < w.length)] at h
    omega
  refine Nat.le_antisymm le (Nat.le_of_not_gt ?_)
  intro less
  have hm : i+w.length < v.length := by omega
  have e : v[i] = v[i+w.length] := by
    rw [← markAt hi, ← markAt hm, period i hi, period _ hm,← Nat.add_assoc,Nat.add_mod_right]
  have f : v[i] = v[j] := by
    rw [← markAt hi,← markAt hj,period i hi,period j hj,nd.getElem_inj.mp eq]
  exact few i _ j hi hm hj (by omega) less e (e.symm.trans f)

theorem toSteps (nd : w.Nodup) (frag : Fragment w v) (few : sparse v) : steps v w.length := by
  by_cases pos : 0 < w.length
  · obtain ⟨q,_,p⟩ := phaseOf pos frag
    exact fromPeriod nd p pos few
  intro i j hi hj
  have p := List.length_pos_of_mem (mem_fragment frag (List.getElem_mem hi))
  omega

theorem before (h : steps v n) : (v.take n).Nodup := by
  rw [List.nodup_iff_eq_of_getElem_eq]
  intro i j hi hj eq
  rw [List.getElem_take,List.getElem_take] at eq
  rw [List.length_take] at hi hj
  rcases Nat.lt_trichotomy i j with lt|e|gt
  · have := h i j (by omega) (by omega) lt eq
    omega
  · exact e
  have := h j i (by omega) (by omega) gt eq.symm
  omega

theorem full {g : Word} (h : steps v n) (enough : n ≤ v.length) (sub : v ⊆ g)
    (bound : g.length ≤ n) : g ⊆ v.take n := by
  intro a ha
  apply Classical.byContradiction
  intro absent
  have more := List.nodup_cons.mpr ⟨absent,before h⟩
  have small := more.length_le_of_subset (List.cons_subset.mpr
    ⟨ha,List.Subset.trans (List.take_subset n v) sub⟩)
  rw [List.length_cons,List.length_take_of_le enough] at small
  omega

theorem toPeriod (h : steps v n) (sub : v ⊆ v.take n) (enough : n ≤ v.length) :
    Periodic (v.take n) v 0 := by
  intro j hj
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp (sub (List.getElem_mem hj))
  have len := List.length_take_of_le enough
  rw [List.getElem_take] at eq
  have hmod : j%n = i := by
    by_cases lt : j < n
    · rw [Nat.mod_eq_of_lt lt]
      exact ((before h).getElem_inj (hi := hi) (hj := by omega)).mp
        (by simpa [List.getElem_take] using eq) |>.symm
    have a := h i j (by omega) hj (by omega) eq
    rw [← a,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  rw [Nat.zero_add,len,hmod,markAt hj,markAt hi,List.getElem_take,eq]

end Zodiac.Inverse
