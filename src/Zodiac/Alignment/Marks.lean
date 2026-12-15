import Zodiac.Alignment.Restricted
import Zodiac.Alignment.Population
import Zodiac.Alignment.Uniqueness

namespace Zodiac.Alignment

def attach (xs : List Slot) : Placement :=
  match xs with
  | [a,e,m] => (a,e,m,seat '[',seat 'z')
  | _ => observed

def takeThree (p : Placement) := [p.1,p.2.1,p.2.2.1]

theorem extract (v : List Slot) (h : v.length = 3) : takeThree (attach v) = v := by
  match v with
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at h
  | [_,_,_] => rfl

theorem attach_valid (xs : List Slot) (len : xs.length = 3)
    (d : xs.Nodup) (sub : ∀ a ∈ xs, a ∈ capitals) :
    tied (attach xs) ∧ (elements (attach xs)).Nodup := by
  have notHook : seat '[' ∉ capitals := by decide +kernel
  have notZ : seat 'z' ∉ capitals := by decide +kernel
  have ne : seat '[' ≠ seat 'z' := by decide +kernel
  match xs with
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at len
  | [a,e,m] =>
    simp [attach, elements, tied] at *
    grind

theorem markedPopulation :
    ∃ ps : List Placement, ps.Nodup ∧ ps.length = 2730 ∧
      ∀ p, p ∈ ps ↔ tied p ∧ (elements p).Nodup := by
  have h : capitals.Nodup := (List.nodup_finRange 26).sublist List.filter_sublist
  refine ⟨(draws capitals 3).map attach, ?_, ?_, ?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (draw_unique capitals 3 h)
    intro a b x y ne eq
    exact ne ((extract a ((in_draws 3 h a).mp x).1).symm.trans
      ((congrArg takeThree eq).trans (extract b ((in_draws 3 h b).mp y).1)))
  · rw [List.length_map, draw_count, show capitals.length = 15 by decide +kernel]
    rfl
  · rintro ⟨a,e,m,k,z⟩
    simp only [List.mem_map, in_draws 3 h]
    constructor
    · rintro ⟨v,⟨len,d,sub⟩,eq⟩
      rw [← eq]
      exact attach_valid v len d sub
    · rintro ⟨⟨ca,ce,cm,rfl,rfl⟩,d⟩
      refine ⟨[a,e,m],⟨rfl,?_,?_⟩,rfl⟩
      · simp [elements] at d
        simp
        grind
      · simp [ca,ce,cm]

theorem marks (r : Shift) (p : Placement) (t : tied p) (a : Accept .four r p) :
    (r = 5 ∨ r = 6) ∧ exactAt r 'A' p.1 = true ∧ exactAt r 'E' p.2.1 = true ∧
      exactAt r 'M' p.2.2.1 = true := by
  obtain ⟨_,_,_,hk,hz⟩ := t
  have flag (u v w : Bool) (h : 4 ≤ [u,v,w,exactAt r '[' (seat '['),exactAt r 'z' (seat 'z')].count true) :
      (r = 5 ∨ r = 6) ∧ u = true ∧ v = true ∧ w = true := by
    have k : exactAt r '[' (seat '[') = decide (r = 5) := by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      exact ⟨fun b => agree (Or.inr (Or.inl rfl)) b (by decide +kernel), fun e => by rw [e]; decide +kernel⟩
    have z : exactAt r 'z' (seat 'z') = decide (r = 6) := by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      exact ⟨fun b => agree (Or.inr (Or.inr rfl)) b (by decide +kernel), fun e => by rw [e]; decide +kernel⟩
    rw [k,z] at h
    have diff : (5 : Shift) ≠ 6 := by decide
    simp [List.count_cons] at h
    grind
  apply flag
  rw [← hk,← hz]
  exact a.2.1

theorem onlySix {p : Placement} {r : Shift} (t : tied p) (a : Accept .four r p) : p ∈ six := by
  have five : ∀ x : Slot, x ∈ capitals →
      (exactAt 5 'A' x = true → x = seat 'M' ∨ x = seat 'E') ∧
      (exactAt 5 'E' x = true → x = seat 'L') ∧
      (exactAt 5 'M' x = true → x = seat 'F' ∨ x = seat 'H') := by decide +kernel
  have sixes : ∀ x : Slot, x ∈ capitals →
      (exactAt 6 'A' x = true → x = seat 'A' ∨ x = seat 'H') ∧
      (exactAt 6 'E' x = true → x = seat 'E') ∧
      (exactAt 6 'M' x = true → x = seat 'M') := by decide +kernel
  obtain ⟨rfl|rfl,a1,a2,a3⟩ := marks r p t a
  · obtain ⟨ha,he,hm,hk,hz⟩ := t
    have x := (five _ ha).1 a1
    have y := (five _ he).2.1 a2
    have w := (five _ hm).2.2 a3
    simp [six,marked]
    grind
  · obtain ⟨ha,he,hm,hk,hz⟩ := t
    have x := (sixes _ ha).1 a1
    have y := (sixes _ he).2.1 a2
    have w := (sixes _ hm).2.2 a3
    simp [six,marked]
    grind

theorem allSix {p : Placement} (h : p ∈ six) :
    tied p ∧ ∃ r, Accept .close r p := by
  simp only [six, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨?_,6,?_⟩
    · unfold tied; decide +kernel
    · unfold Accept; decide +kernel
  · refine ⟨?_,6,?_⟩
    · unfold tied; decide +kernel
    · unfold Accept; decide +kernel
  · refine ⟨?_,5,?_⟩
    · unfold tied; decide +kernel
    · unfold Accept; decide +kernel
  · refine ⟨?_,5,?_⟩
    · unfold tied; decide +kernel
    · unfold Accept; decide +kernel
  · refine ⟨?_,5,?_⟩
    · unfold tied; decide +kernel
    · unfold Accept; decide +kernel
  · refine ⟨?_,5,?_⟩
    · unfold tied; decide +kernel
    · unfold Accept; decide +kernel

theorem toFour {q : Quality} {p : Placement} {r : Shift}
    (a : Accept q r p) : Accept .four r p := by
  have bound : threshold .four ≤ threshold q := by cases q <;> decide
  exact ⟨a.1, Nat.le_trans bound a.2.1, by simp⟩

theorem impossible {p : Placement} (t : tied p) (r : Shift) (h : Accept .perfect r p) : False := by
  have b := h.2.1
  have u (a e m k z : Bool) (g : 5 ≤ [a,e,m,k,z].count true) : k = true ∧ z = true := by
    simp [List.count_cons] at g
    grind
  have v := u _ _ _ _ _ b
  obtain ⟨_,_,_,hk,hz⟩ := t
  have k : exactAt r '[' p.2.2.2.1 = true := v.1
  have z : exactAt r 'z' p.2.2.2.2 = true := v.2
  rw [hk] at k
  rw [hz] at z
  have kr : r = 5 := agree (Or.inr (Or.inl rfl)) k (by decide +kernel)
  have zr : r = 6 := agree (Or.inr (Or.inr rfl)) z (by decide +kernel)
  exact (by decide : (5 : Shift) ≠ 6) (kr.symm.trans zr)

theorem restricted : Restricted := by
  refine ⟨markedPopulation, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro p
    constructor
    · rintro ⟨h,r,a⟩
      exact onlySix h a
    · intro h
      obtain ⟨t,r,a⟩ := allSix h
      exact ⟨t,r,toFour a⟩
  · intro p
    refine ⟨?_,allSix⟩
    rintro ⟨t,r,a⟩
    exact onlySix t (toFour a)
  · exact fun _ t r => impossible t r

end Zodiac.Alignment
