import Zodiac.Slots.Period

namespace Zodiac.Slots

open Rotation

theorem phaseOf {c w : Word} (hc : 0 < c.length) (frag : Fragment c w) :
    ∃ p < c.length, Periodic c w p := by
  obtain ⟨n, l, r, eq⟩ := frag
  refine ⟨l.length % c.length, Nat.mod_lt _ hc, ?_⟩
  intro i hi
  have bound : l.length + i < (copies c n).length := by
    rw [← eq]
    simp only [List.length_append]
    omega
  rw [Nat.mod_add_mod, ← copiesMark _ n _ bound, ← eq, markAt hi]
  have hl : l.length + i < (l ++ w).length := by simp [hi]
  rw [markAt (show l.length + i < (l ++ w ++ r).length by simp only [List.length_append]; omega),
    List.getElem_append_left hl, List.getElem_append_right (Nat.le_add_right _ _)]
  simp

theorem phaseTo {c w : Word} {p : Nat} (hc : 0 < c.length) (placed : Periodic c w p) :
    Fragment c w := by
  let n := p + w.length
  let text := copies c n
  have size : p + w.length ≤ text.length := by
    unfold text
    rw [copiesLength]
    exact Nat.le_mul_of_pos_right n hc
  have hw : w = (text.drop p).take w.length := by
    apply List.ext_getElem
    · rw [List.length_take, List.length_drop]
      omega
    · intro i hi hj
      have bound : p + i < text.length := by omega
      rw [List.getElem_take, List.getElem_drop, ← markAt hi, ← markAt bound]
      exact (placed i hi).trans (copiesMark c n (p+i) bound).symm
  refine ⟨n, text.take p, (text.drop p).drop w.length, ?_⟩
  change text.take p ++ w ++ (text.drop p).drop w.length = text
  have mid : w ++ (text.drop p).drop w.length = text.drop p :=
    (congrArg (fun z => z ++ (text.drop p).drop w.length) hw).trans (List.take_append_drop _ _)
  rw [List.append_assoc, mid, List.take_append_drop]

theorem cancelShift {p i j k : Nat} (e : (p+i)%k = (p+j)%k) : i%k = j%k := by
  obtain ⟨u,v,h⟩ := Nat.mod_eq_mod_iff.mp e
  exact Nat.mod_eq_mod_iff.mpr ⟨u,v,by omega⟩

def shift (c : Word) (p : Nat) : Word :=
  List.ofFn (fun i : Fin c.length => mark c ((p+i.val)%c.length))

@[simp] theorem shiftLength (c : Word) (p : Nat) : (shift c p).length = c.length := by
  simp [shift]

theorem shiftMark (c : Word) (p i : Nat) (h : i < c.length) :
    mark (shift c p) i = mark c ((p+i)%c.length) := by
  rw [markAt (show i < (shift c p).length by simpa using h)]
  simp [shift]

theorem shiftNodup {c : Word} (p : Nat) (h : c.Nodup) : (shift c p).Nodup := by
  rw [List.nodup_iff_eq_of_getElem_eq]
  intro i j hi hj eq
  rw [← markAt hi, ← markAt hj] at eq
  rw [shiftLength] at hi hj
  have hc : 0 < c.length := by omega
  rw [shiftMark _ _ i hi, shiftMark _ _ j hj, markAt (Nat.mod_lt _ hc),
    markAt (Nat.mod_lt _ hc)] at eq
  simpa only [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using cancelShift ((List.Nodup.getElem_inj h).mp eq)


theorem shifted {c w : Word} {p q t : Nat} (hc : 0 < c.length) (placed : Periodic c w q)
    (same : (p + t)%c.length = q%c.length) : Periodic (shift c p) w t := by
  intro i hi
  rw [placed i hi, shiftLength, shiftMark _ _ _ (Nat.mod_lt _ hc), Nat.add_mod_mod, ← Nat.add_assoc,
    ← Nat.mod_add_mod (p+t) c.length i, same, Nat.mod_add_mod]

theorem periodLimit : PeriodLimit := by
  intro x y h
  constructor
  · intro valid
    obtain ⟨c,nd,_,len,hx,hy⟩ := (bounded x y).mp valid
    have hc : 0 < c.length := by
      apply Nat.pos_of_ne_zero
      intro he
      have nil : c = [] := List.eq_nil_of_length_eq_zero (by omega)
      have sx : x ⊆ c := fun _ he => mem_fragment hx he
      have sy : y ⊆ c := fun _ he => mem_fragment hy he
      have x0 := List.subset_nil.mp (nil ▸ sx : x ⊆ [])
      have y0 := List.subset_nil.mp (nil ▸ sy : y ⊆ [])
      simp [x0,y0] at h
    obtain ⟨p,hp,left⟩ := phaseOf hc hx
    obtain ⟨q,_,right⟩ := phaseOf hc hy
    let t := (c.length - p + q)%c.length
    refine ⟨shift c p, t, shiftNodup p nd, by simpa using len, ?_,
      shifted hc left (by simp), shifted hc right ?_⟩
    · rw [shiftLength]
      exact Nat.mod_lt _ hc
    · unfold t
      rw [Nat.add_mod_mod, ← Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt hp), Nat.add_mod_left]
  · rintro ⟨c,t,nd,_,ht,left,right⟩
    have hc : 0 < c.length := by omega
    exact ⟨c,nd,phaseTo hc left,phaseTo hc right⟩

end Zodiac.Slots
