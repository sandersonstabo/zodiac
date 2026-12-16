import Zodiac.Precedence.Pairs

namespace Zodiac.Precedence

theorem fromCell {k : Key Char} {s : Nat} {p : Letters} (sp : spelled k s p) :
    matchCell k (cell s p) := by
  intro j c _ h
  unfold cell at h
  split at h
  · contradiction
  have used := sp.2 _ _ h
  rw [show s+(j-s)=j by omega] at used
  exact used

theorem fromStamp {k : Key Char} {r i : Nat} {p q : Letters}
    (x : spelled k r p) (y : spelled k i q) : matchCell k (stamp r i p q) := by
  intro j c lt h
  unfold stamp at h
  cases hx : cell r p j with
  | none =>
    rw [hx] at h
    exact fromCell y _ _ lt h
  | some a =>
    rw [hx] at h
    exact fromCell x _ _ lt (hx.trans h)

theorem empty {i j : Nat} {q : Letters} (off : j < i ∨ i + q.length ≤ j) :
    cell i q j = none := by
  unfold cell
  split
  · rfl
  exact List.getElem?_eq_none (by omega)

theorem agrees {r j : Nat} {p : Letters} : cell r p (r+j) = p[j]? := by
  unfold cell
  rw [ite_eq_right (by omega),Nat.add_sub_cancel_left]

theorem criterion : Criterion := by
  intro r i p q u v split
  constructor
  · rintro ⟨_,k,x,y⟩
    exact necessary (fromStamp x y)
  intro ok
  obtain ⟨k,h⟩ := found ok
  refine ⟨split,k,⟨u,?_⟩,⟨v,?_⟩⟩
  · intro j c eq
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp eq
    apply h _ _ (by omega)
    rw [stamp,agrees,eq]
    rfl
  intro j c eq
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp eq
  apply h _ _ (by omega)
  unfold apart at split
  rw [stamp,empty (i:=r) (q:=p) (j:=i+j) (by omega),agrees,eq]
  rfl

end Zodiac.Precedence
