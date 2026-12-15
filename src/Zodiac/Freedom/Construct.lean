import Zodiac.Freedom.Reassign

namespace Zodiac.Freedom

open Rotation Misprint

def choicesFor (f : Copy) (k : Key Char) : Word :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZ".toList.filter fun c =>
    decide ((project k c (short.map f)).length ≤ 1 ∧ (project k c (long.map f)).Nodup)

def mutableSigns (f : Copy) (k : Key Char) := project k 'B' (long.map f)

def Valid (p : Placement) (f : Copy) (k : Key Char) (n : Nat) :=
  let pool := choicesFor f k
  let signs := mutableSigns f k
  20 ≤ pool.length ∧ n ≤ signs.length ∧ pool.Nodup ∧ signs.Nodup ∧ 'B' ∈ pool ∧
    (poolView k pool (long.map f)).Nodup ∧ ∀ s ∈ name ++ words p, s.2 ≠ 'B'

instance (p : Placement) (f : Copy) (k : Key Char) (n : Nat) : Decidable (Valid p f k n) := by
  unfold Valid
  infer_instance

theorem familyOf {p : Placement} {f : Copy} {k : Key Char} {n : Nat}
    {extra : Copy → Key Char → Prop}
    (ok : Realized p f k) (inside : Within f k) (valid : Valid p f k n)
    (preserve : ∀ l : Key Char, (∀ a, k a ≠ 'B' → l a = k a) → extra f l) :
    Family p n 20 extra := by
  let pool := choicesFor f k
  let signs := mutableSigns f k
  obtain ⟨size,avail,nd,distinct,hasB,clean,locked⟩ := valid
  let letter := fun v : Fin 20 => pool[v.val]'(Nat.lt_of_lt_of_le v.isLt size)
  let update := fun (choice : Fin n → Fin 20) (a : Char) =>
    if h : signs.idxOf a < n then letter (choice ⟨_,h⟩) else k a
  have fixed (choice : Fin n → Fin 20) (a : Char) (ne : k a ≠ 'B') : update choice a = k a := by
    have missing : a ∉ signs := fun m => ne (of_decide_eq_true (List.mem_filter.mp m).2)
    unfold update
    rw [dite_eq_right (show ¬signs.idxOf a < n by
      rw [List.idxOf_eq_length missing]; exact Nat.not_lt_of_le avail)]
  have change (choice : Fin n → Fin 20) (a : Char) (ne : update choice a ≠ k a) :
      k a ∈ pool ∧ update choice a ∈ pool := by
    have before : k a = 'B' := Classical.byContradiction (fun h => ne (fixed choice a h))
    refine ⟨before.symm ▸ hasB,?_⟩
    unfold update
    split
    · exact List.getElem_mem _
    · exact before.symm ▸ hasB
  refine ⟨f,update,?_,?_⟩
  · intro choice
    refine ⟨⟨?_,ok.2⟩,?_,preserve _ (fixed choice)⟩
    · apply flexible ok.1 clean _ _ (change choice)
      · exact fun v hv => (of_decide_eq_true (List.mem_filter.mp hv).2).1
      · exact fun s hs => fixed choice _ (fun e => locked _ hs ((ok.1.1 _ hs).symm.trans e))
    · intro i hi
      refine ⟨(inside _ hi).1,?_⟩
      by_cases h : update choice (f i) = k (f i)
      · exact h.symm ▸ (inside _ hi).2
      · exact (List.mem_filter.mp (change choice _ h).2).1
  · intro a b same
    funext i
    have bound : i.val < signs.length := Nat.lt_of_lt_of_le i.isLt avail
    have occurs : signs[i.val] ∈ long.map f := (List.mem_filter.mp (List.getElem_mem bound)).1
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp occurs
    have eval (w : Fin n → Fin 20) : update w (f j) = letter (w i) := by
      have pos : signs.idxOf (f j) = i.val := by rw [eq]; exact distinct.idxOf_getElem _ bound
      simp [update,pos,i.isLt]
    have both := same j hj
    rw [eval,eval] at both
    exact Fin.ext (nd.getElem_inj.mp both)

end Zodiac.Freedom
