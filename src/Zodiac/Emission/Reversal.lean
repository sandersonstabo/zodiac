import Zodiac.Emission.Direction

namespace Zodiac.Emission

theorem endStep (m q e : Nat) (f : Cycle) (ys : List Nat) (b a : Nat) :
    chain m q e f (ys ++ [b,a]) = cost m q e f b a * chain m q e f (ys ++ [b]) := by
  induction ys with
  | nil => simp [chain]
  | cons y ys ih =>
    cases ys with
    | nil => simp [chain, Nat.mul_comm]
    | cons z zs =>
      simp only [List.cons_append] at ih ⊢
      change cost m q e f y z * chain m q e f (z :: (zs ++ [b,a])) =
        cost m q e f b a * (cost m q e f y z * chain m q e f (z :: (zs ++ [b])))
      rw [ih, Nat.mul_left_comm]

theorem reflected (m q e : Nat) (f g : Cycle) (hi : inverseOn m f g)
    (xs : List Nat) (h : ∀ a ∈ xs, a < m) :
    chain m q e f xs = chain m q e g xs.reverse := by
  induction xs with
  | nil => rfl
  | cons a ys ih =>
    cases ys with
    | nil => rfl
    | cons b tail =>
      simp only [List.mem_cons, forall_eq_or_imp] at h
      have hc : cost m q e f a b = cost m q e g b a := by
        simp only [cost, weight, hi a b h.1 h.2.1]
      rw [chain, hc, ih (by simpa using h.2), List.reverse_cons,
        List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append, endStep]

theorem backwards (m q e : Nat) (f g : Cycle) (hi : inverseOn m f g)
    (xs : List (List Nat)) (h : ∀ ys ∈ xs, ∀ a ∈ ys, a < m) :
    joint m q e f xs = joint m q e g (xs.map List.reverse) := by
  unfold joint
  rw [List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  exact fun s hs => reflected m q e f g hi s (h s hs)

theorem orbitSymmetry : OrbitSymmetry := by
  intro m q e rotations rev xs hp hi bound
  let F := fun f => joint m q e f (xs.map List.reverse)
  have eq : rotations.map (fun f => joint m q e f xs) = (rotations.map rev).map F := by
    rw [List.map_map]
    apply List.map_congr_left
    exact fun f hf => backwards m q e f (rev f) (hi f hf) xs bound
  rw [eq]
  have preserve (us vs : List Nat) (hs : us.Perm vs) : us.sum = vs.sum := by
    induction hs with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp [Nat.add_left_comm]
    | trans _ _ ih ih' => exact ih.trans ih'
  exact preserve _ _ (hp.map F)

theorem stepReversal : StepReversal := by
  intro m a b ha hb
  unfold reflection
  have aux (x : Nat) (h : x < m) :
      (x+1)%m = if x+1 = m then 0 else x+1 := by
    split
    · next e => rw [e, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega)]
  rw [aux a ha, aux _ (by omega)]
  split <;> split <;> omega

end Zodiac.Emission
