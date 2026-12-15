import Zodiac.Alignment.Count
import Zodiac.Alignment.Uniqueness

namespace Zodiac.Alignment

def right (r : Shift) (s : Slot) : Slot := s + ⟨r.val, by omega⟩
def left (r : Shift) (s : Slot) : Slot := s - ⟨r.val, by omega⟩

theorem inverse (r : Shift) (s : Slot) :
    right r (left r s) = s ∧ left r (right r s) = s := by
  constructor <;> apply Fin.ext <;> simp only [right,left,Fin.val_add,Fin.val_sub] <;> omega

def shift (f : Slot → Slot) (p : Placement) : Placement :=
  (f p.1, f p.2.1, f p.2.2.1, f p.2.2.2.1, f p.2.2.2.2)

theorem both (r : Shift) (p : Placement) :
    shift (left r) (shift (right r) p) = p ∧ shift (right r) (shift (left r) p) = p := by
  constructor <;> simp only [shift, (inverse r _).1, (inverse r _).2]

theorem same_sign (r : Shift) (s : Slot) (d : Nat) :
    signs 0 (right r s) d = signs r s d := by
  apply congrArg shortSign
  apply Fin.ext
  simp only [Fin.ofNat, right, Fin.val_add, Fin.val_zero, Nat.add_zero]
  rw [← Nat.mod_add_mod ((s.val + r.val) % 26) 13 d, Nat.mod_mod_of_dvd _ (by decide : 13 ∣ 26),
      Nat.mod_add_mod]

theorem shift_distinct (r : Shift) (p : Placement) :
    (elements (shift (right r) p)).Nodup ↔ (elements p).Nodup := by
  change ((elements p).map (right r)).Nodup ↔ _
  constructor
  · intro h
    have j := uniqueImage (f := left r) h (fun a b e =>
      (inverse r a).1.symm.trans ((congrArg (right r) e).trans (inverse r b).1))
    simp only [List.map_map, Function.comp_def, (inverse r _).2] at j
    exact List.map_id (l := elements p) ▸ j
  · exact fun h => uniqueImage h (fun a b e =>
      (inverse r a).2.symm.trans ((congrArg (left r) e).trans (inverse r b).2))

theorem move (q : Quality) (r : Shift) (p : Placement) :
    Accept q 0 (shift (right r) p) ↔ Accept q r p := by
  simp only [Accept, shift_distinct]
  simp only [matchesAt, tests, shift, nearAt, exactAt, same_sign]

def rotated (q : Quality) (r : Shift) := (zero q).map (shift (left r))

theorem in_rotated {q : Quality} {r : Shift} {p : Placement} :
    p ∈ rotated q r ↔ Accept q r p := by
  rw [rotated, List.mem_map, ← move, ← in_zero]
  constructor
  · rintro ⟨u,h,rfl⟩
    exact (both r u).2.symm ▸ h
  · exact fun h => ⟨_,h,(both r p).1⟩

theorem per_shift (q : Quality) (r : Shift) : (rotated q r).Nodup :=
  uniqueImage (zero_unique q) fun a b e =>
    (both r a).2.symm.trans ((congrArg (shift (right r)) e).trans (both r b).2)

theorem sum_counts (q : Quality) : Exactly q (13 * (zero q).length) := by
  refine ⟨(List.finRange 13).flatMap (rotated q), ?_, ?_, ?_⟩
  · exact uniqueUnion (List.nodup_finRange 13) (per_shift q) fun r s p h k =>
      uniqueShift q q p r s (in_rotated.mp h) (in_rotated.mp k)
  · rw [List.length_flatMap]
    have sizes : (fun r => (rotated q r).length) = Function.const Shift (zero q).length := by
      funext r
      exact List.length_map _
    rw [sizes, List.map_const, List.sum_replicate_nat, List.length_finRange]
  · intro p
    simp only [List.mem_flatMap, List.mem_finRange, true_and, in_rotated]

theorem census : Census := by
  refine ⟨?_,?_,?_⟩
  · simpa only [perfect_count] using sum_counts .perfect
  · simpa only [near_count] using sum_counts .close
  · simpa only [partial_count] using sum_counts .four

end Zodiac.Alignment
