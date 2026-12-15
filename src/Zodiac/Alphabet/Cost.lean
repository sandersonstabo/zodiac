import Zodiac.Alphabet.Construction

namespace Zodiac.Alphabet

open Rotation

variable {α : Type} [DecidableEq α] {k : Key α} {u v w : α}

omit [DecidableEq α] in
theorem contains {p q r : α} {xs : List α} (hp : p ∈ xs) (hq : q ∈ xs) (hr : r ∈ xs) :
    [p,q,r] ⊆ xs := by
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl <;> assumption

omit [DecidableEq α] in
theorem in_old {c : Char} {extra : List α} (seen : c ∈ z13) :
    k c ∈ z13.map k ++ extra :=
  List.mem_append_left _ (List.mem_map_of_mem seen)

theorem three (s : Solo k) (t : ObeysTriples k) (unique : [u,v,w].Nodup)
    (fu : Fresh k u) (fv : Fresh k v) (fw : Fresh k w) : Budget k 3 := by
  refine ⟨_, [u,v,w], Nat.le_refl _, give (paired := false) s t unique ?_ (blank fv) ?_ ?_⟩
  · simp [blank fu, permitted, ordinary]
  · simp [blank fw, permitted]
  · exact fun _ h => List.mem_append_right _ h

theorem two_hook (s : Solo k) (t : ObeysTriples k) (h : hookAlone k = true)
    (uv : u ≠ v) (fu : Fresh k u) (fv : Fresh k v) : Budget k 2 := by
  have hook : '[' ∈ z13 := by decide +kernel
  have unique : [k '[',u,v].Nodup := by simp [safe hook fu, safe hook fv, uv]
  refine ⟨_, [u,v], Nat.le_refl _, give (paired := false) s t unique ?_ (blank fu) ?_ ?_⟩
  · simp [(split_hook h).1, permitted, ordinary]
  · simp [blank fv, permitted]
  · exact contains (in_old hook) (by simp) (by simp)

theorem eligible {c : Char} (mem : c ∈ ['E','z','K']) :
    c ∈ z13 ∧ [c] ∈ permitted false 2 :=
  (by decide +kernel : ∀ d ∈ ['E','z','K'], d ∈ z13 ∧ [d] ∈ permitted false 2) c mem

theorem two_reuse (s : Solo k) (t : ObeysTriples k) (spare : spareClass k = true)
    (uv : u ≠ v) (fu : Fresh k u) (fv : Fresh k v) : Budget k 2 := by
  obtain ⟨c, hc, shape⟩ := reusable spare
  obtain ⟨seen, allowed⟩ := eligible hc
  have unique : [u,v,k c].Nodup :=
    by simp [Ne.symm (safe seen fu), Ne.symm (safe seen fv), uv]
  obtain ⟨b, template⟩ : ∃ b, group k (k c) ∈ permitted b 2 := by
    rcases shape with e | ⟨_,e⟩
    · exact ⟨false, e ▸ allowed⟩
    · exact ⟨true, by simp [permitted, e]⟩
  refine ⟨_, [u,v], Nat.le_refl _, give (paired := b) s t unique ?_ (blank fv) template ?_⟩
  · cases b <;> simp [blank fu, permitted, ordinary]
  · exact contains (by simp) (by simp) (in_old seen)

theorem one (s : Solo k) (t : ObeysTriples k) (h : hookAlone k = true)
    (spare : spareClass k = true) (fu : Fresh k u) : Budget k 1 := by
  have hook : '[' ∈ z13 := by decide +kernel
  obtain ⟨c, hc, shape⟩ := reusable spare
  obtain ⟨seen, allowed⟩ := eligible hc
  obtain ⟨singleton, separate⟩ := split_hook h
  have unique : [k '[',u,k c].Nodup :=
    by simp [safe hook fu, Ne.symm (safe seen fu), separate c hc]
  have template : group k (k c) ∈ permitted false 2 := by
    rcases shape with e | ⟨_,e⟩
    · rw [e]; exact allowed
    · have clash : '[' ∈ group k (k c) := by rw [e]; simp
      exact False.elim (separate c hc (mem_group.mp clash).2)
  refine ⟨_, [u], Nat.le_refl _, give (paired := false) s t unique ?_ (blank fu) template ?_⟩
  · simp [singleton, permitted, ordinary]
  · exact contains (in_old hook) (by simp) (in_old seen)

theorem upper (s : Solo k) (t : ObeysTriples k) (pool : List α) (unique : pool.Nodup)
    (fresh : ∀ a ∈ pool, Fresh k a) (enough : required k ≤ pool.length) :
    Budget k (required k) := by
  have enough3 : 3 ≤ pool.length → Budget k 3 := by
    intro h
    match pool with
    | [] | [_] | [_,_] => simp at h
    | a :: b :: c :: _ =>
      exact three s t (u := a) (v := b) (w := c) (by simp at unique ⊢; grind)
        (fresh _ (by simp)) (fresh _ (by simp)) (fresh _ (by simp))
  have enough2 (h : 2 ≤ pool.length) : ∃ a b, a ≠ b ∧ Fresh k a ∧ Fresh k b := by
    match pool with
    | [] | [_] => simp at h
    | a :: b :: _ =>
      exact ⟨a,b, by simp at unique; grind, fresh _ (by simp), fresh _ (by simp)⟩
  cases h : hookAlone k <;> cases q : spareClass k <;>
    simp only [required, h, q, Bool.toNat_true, Bool.toNat_false] at enough ⊢
  · exact enough3 enough
  · obtain ⟨a,b,ne,fa,fb⟩ := enough2 enough
    exact two_reuse s t q ne fa fb
  · obtain ⟨a,b,ne,fa,fb⟩ := enough2 enough
    exact two_hook s t h ne fa fb
  · match pool with
    | [] => simp at enough
    | a :: _ => exact one s t h q (fresh a (by simp))

theorem minimum {n : Nat} (h : Budget k n) : Solo k ∧ ObeysTriples k ∧ required k ≤ n := by
  obtain ⟨other, _, bound, valid⟩ := h
  obtain ⟨s,t⟩ := necessary ⟨other, valid.1, valid.2.1⟩
  exact ⟨s, t, Nat.le_trans (lower valid) bound⟩

theorem enough {m n : Nat} (h : Budget k m) (le : m ≤ n) : Budget k n := by
  obtain ⟨other, extra, size, sol⟩ := h
  exact ⟨other, extra, Nat.le_trans size le, sol⟩

theorem exactCost : ExactCost := by
  intro key n
  refine ⟨minimum, ?_⟩
  rintro ⟨s,t,cost⟩
  obtain ⟨u,v,w,unique,fu,fv,fw⟩ := three_spare (List.nodup_finRange 26) (by simp) key
  apply enough _ cost
  apply upper s t _ unique
  · simpa only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      using And.intro fu (And.intro fv fw)
  · simp only [required, List.length_cons, List.length_nil]
    omega

def minimal (c : Char) : Fin 6 :=
  if c = '0' then 0 else if c ∈ ['N','M'] then 1 else 2

theorem sixEnough : SixEnough := by
  have s : Solo minimal := solo_iff.mpr (by decide +kernel)
  have t : ObeysTriples minimal := by unfold ObeysTriples; decide +kernel
  exact ⟨spareKey minimal 3 4 5, fill_all s t (by decide +kernel)
    (by unfold Fresh; decide +kernel) (by unfold Fresh; decide +kernel)
    (by unfold Fresh; decide +kernel)⟩

def hard (c : Char) : Fin 26 := (minimal c).castLE (by decide +kernel)

theorem threeNeeded : ThreeNeeded := by
  have s : Solo hard := solo_iff.mpr (by decide +kernel)
  have t : ObeysTriples hard := by unfold ObeysTriples; decide +kernel
  refine ⟨hard, (exactCost hard 3).mpr ⟨s, t, by decide +kernel⟩, ?_⟩
  intro h
  exact (by decide +kernel : ¬ required hard ≤ 2) (minimum h).2.2

end Zodiac.Alphabet
