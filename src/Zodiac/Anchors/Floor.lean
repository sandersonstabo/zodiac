import Zodiac.Anchors.Alternatives

namespace Zodiac.Anchors

open Rotation Clues Interior Partial Counting

theorem total (k : Key Char) (x y : Char) :
    mismatches k (span x y) = mismatches k outline + miss k 'E' x + miss k '[' y := by
  simp [span,mismatches,miss,Nat.add_assoc]

theorem extra {k : Key Char} (hk : Cycling k) {m : Mask} (hm : m ∈ options) :
    3 + 2*miss k 'N' 'M' + 3*miss k '0' 'O' ≤ mismatches k outline + mismatches k m := by
  obtain ⟨a,b,_⟩ := barriers k hk _ hm
  obtain ⟨s,l,_⟩ := cells k
  unfold miss at s l ⊢
  by_cases h : k 'M' = 'N'
  · have z : k 'z' ≠ 'N' := fun e => separation hk (e.trans h.symm)
    rw [ite_eq_right z] at s
    specialize b h
    omega
  rw [ite_eq_right h] at s l
  by_cases i : k 'A' = 'A'
  · specialize a i
    omega
  rw [ite_eq_right i] at s l
  omega

theorem branches {k : Key Char} (hk : Cycling k) {m : Mask} (hm : m ∈ options)
    (small : mismatches k outline + mismatches k m ≤ 3) :
    (k '[' = 'R' ∧ (k 'E' ∈ alphabet → k 'E' ∈ completions)) ∨
    (k '[' = 'I' ∧ (k 'E' ∈ alphabet → k 'E' ∈ second)) := by
  by_cases h : k 'M' = 'N'
  · have b := (barriers k hk _ hm).2.1 h
    have low := (lower hk hm).2.2.1
    have known := missing hk (by omega) hm (by omega)
    exact .inr ⟨known ('[','I') (by decide +kernel),possibleE hk known⟩
  obtain ⟨s,l,_⟩ := cells k
  unfold miss at s l
  rw [ite_eq_right h] at s l
  have low := lower hk hm
  have tight : Tight k m := ⟨hk,hm,by omega,by omega⟩
  have known := (force tight).2
  refine .inl ⟨known ('[','R') (by decide +kernel),?_⟩
  intro hx
  rcases exclusions _ hx with yes | ⟨p,hp,no⟩
  · exact yes
  have seen : Inside fixed := by decide +kernel
  exact (no (pair_ok hk (seen p hp)
    (show 'E' ∈ z13 ++ z32 by decide +kernel) (known _ hp) rfl)).elim

theorem constraints {k : Key Char} (hk : Cycling k) {m : Mask} (hm : m ∈ options)
    (small : mismatches k outline + mismatches k m ≤ 4) :
    k 'E' ∉ ['M','O'] := by
  have e := extra hk hm
  unfold miss at e
  have n : k 'N' = 'M' := by
    by_cases u : k 'N' = 'M'
    · exact u
    rw [ite_eq_right u] at e
    omega
  have o : k '0' = 'O' := by
    by_cases u : k '0' = 'O'
    · exact u
    rw [ite_eq_right u] at e
    omega
  intro bad
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bad
  rcases bad with hx | hx
  · exact (by decide +kernel : ¬ allowed ('E','M') ('N','M'))
      (pair_ok hk (by decide +kernel) (by decide +kernel) hx n)
  exact (by decide +kernel : ¬ allowed ('E','O') ('0','O'))
    (pair_ok hk (by decide +kernel) (by decide +kernel) hx o)

theorem floor {x y : Char} (hx : x ∈ alphabet) {n : Nat} (h : Attained x y n) :
    best x y ≤ n := by
  obtain ⟨k,hk,m,hm,bound⟩ := h
  rw [total] at bound
  have low := (lower hk hm).2.2.2.1
  unfold miss at bound
  unfold best
  split
  · omega
  next off =>
    have four : 4 ≤ n := by
      by_cases n4 : 4 ≤ n
      · exact n4
      have i := branches hk hm (by omega)
      by_cases xk : k 'E' = x
      · by_cases yk : k '[' = y
        · subst x
          subst y
          exact (off (i.imp (fun a => ⟨a.2 hx,a.1⟩) (fun a => ⟨a.2 hx,a.1⟩))).elim
        rw [ite_eq_right yk] at bound
        omega
      rw [ite_eq_right xk] at bound
      omega
    split
    next bad =>
      by_cases h5 : 5 ≤ n
      · exact h5
      have avoid := constraints hk hm (by omega)
      have diff : k 'E' ≠ x := fun same => avoid (same.symm ▸ bad.1)
      rw [ite_eq_right diff] at bound
      have i := branches hk hm (by omega)
      have other : k '[' ≠ y := by
        intro same
        rw [←same] at bad
        exact bad.2 (by simp; exact (i.imp And.left And.left).symm)
      rw [ite_eq_right other] at bound
      omega
    exact four

end Zodiac.Anchors
