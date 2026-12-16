import Zodiac.Emission.Statements

namespace Zodiac.Emission

theorem uniform (m q e : Nat) (xs : List Nat) :
    mass m q e none xs = xs.length * q := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    change q + mass m q e none xs = (xs.length + 1) * q
    rw [ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem marked (m q e k : Nat) (xs : List Nat) (h : xs.Nodup) :
    mass m q e (some k) xs = xs.length * e + if k ∈ xs then m * (q - e) else 0 := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp h
    change (e + if x = k then m * (q - e) else 0) + mass m q e (some k) xs = _
    rw [ih ht, List.length_cons, Nat.add_mul, Nat.one_mul]
    by_cases he : x = k
    · subst x
      simp [hx]
      omega
    · simp [he, Ne.symm he]
      omega

theorem partitionList (m q e : Nat) (p : Option Nat) (seen : Nat → Bool) (xs : List Nat) :
    mass m q e p (xs.filter seen) + mass m q e p (xs.filter fun i => !(seen i)) =
      mass m q e p xs := by
  unfold mass
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : seen x <;> simp [h] <;> omega

theorem atRest (m q e : Nat) (p : Option Nat) (h : e ≤ q) (ha : Allowed m p) :
    mass m q e p (List.range m) = m * q := by
  cases p with
  | none => simp [uniform]
  | some k =>
    rw [marked _ _ _ _ _ List.nodup_range]
    simp only [List.length_range, ite_eq_left (List.mem_range.mpr (ha k rfl))]
    rw [← Nat.mul_add, Nat.add_sub_of_le h]

theorem partition : Partition := by
  intro m q e p seen h ha
  have eq : remaining m q e p seen = mass m q e p (free m seen) := by
    cases p with
    | none => exact (uniform _ _ _ _).symm
    | some k =>
      have nodup : (free m seen).Nodup := List.nodup_range.sublist List.filter_sublist
      rw [marked _ _ _ _ _ nodup]
      cases he : seen k <;> simp [remaining, free, he, ha k rfl]
  refine ⟨?_, eq⟩
  rw [eq]
  exact (partitionList _ _ _ _ _ _).trans (atRest _ _ _ _ h ha)

theorem restart : Restart := by
  intro m q e seen
  refine ⟨uniform _ _ _ _, fun next => ?_⟩
  have he : weight m q q next = weight m q e none := by
    funext i
    cases next <;> simp [weight]
  simp [mass, he]

theorem factor {α : Type} (xs : List (α × Nat)) (r : Nat) :
    (xs.map fun y => y.2 * r).sum = (xs.map Prod.snd).sum * r := by
  induction xs <;> simp_all [Nat.add_mul]

theorem probabilityLaw : ProbabilityLaw := by
  intro α advance q h n
  induction n with
  | zero => simp [expand]
  | succ n ih =>
    intro x
    simp only [expand, ih, factor, h]
    rw [Nat.pow_succ, Nat.mul_comm]

theorem forward : Forward := by
  intro α advance n k
  induction n with
  | zero => simp [expand]
  | succ n ih =>
    intro x f
    simp only [Nat.succ_add, expand, ih]

end Zodiac.Emission
