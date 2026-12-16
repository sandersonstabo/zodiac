import Zodiac.Precedence.Criterion

namespace Zodiac.Precedence

open Counting

theorem together {α β : Type} {xs : List α} (nd : xs.Nodup)
    (test : α → β → Prop) (n : α → Nat)
    (h : ∀ x ∈ xs, Size (test x) (n x)) :
    Size (fun p : α × β => p.1 ∈ xs ∧ test p.1 p.2) (xs.map n).sum := by
  let B := fun x => fun p : α × β => p.1 = x ∧ test x p.2
  have rows (x : α) (hx : x ∈ xs) : Size (B x) (n x) := by
    have row := (h x hx).image (fun y => (x,y)) (by simp)
    apply row.transport
    rintro ⟨a,b⟩
    simp [B,eq_comm,and_comm]
  have distinct (a : α) (_ : a ∈ xs) (b : α) (_ : b ∈ xs) (p : α × β)
      (ha : B a p) (hb : B b p) : a=b := ha.1.symm.trans hb.1
  apply (Size.sum nd B n rows distinct).transport
  intro p
  constructor
  · rintro ⟨x,hx,eq,v⟩
    subst x
    exact ⟨hx,v⟩
  rintro ⟨hx,v⟩
  exact ⟨p.1,hx,rfl,v⟩

def ordered (p q : Letters) (r i : Nat) := r+p.length ≤ i ∧ placed p q r i

theorem oneWay (p q : Letters) :
    Size (fun t : Nat × Nat => ordered p q t.1 t.2) (laterCount p q) := by
  let slack := 33-(p.length+q.length)
  let starts := fun x => (List.range (slack-x)).filter fun t => passes (stamp x (x+p.length+t) p q)
  have one (x : Nat) (_ : x ∈ List.range slack) : Size (ordered p q x) (starts x).length := by
    have offsets : Size (fun t => t ∈ starts x) (starts x).length :=
      ⟨starts x,List.nodup_range.filter _,rfl,fun _ => Iff.rfl⟩
    have row := offsets.image (fun t => x+p.length+t) (by intros; omega)
    apply row.transport
    intro i
    constructor
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨lt,ok⟩ := List.mem_filter.mp ht
      have len := List.mem_range.mp lt
      unfold slack at len
      refine ⟨by omega,(criterion _ _ p q (by omega) (by omega) (.inl (by omega))).mpr ok⟩
    rintro ⟨sep,ok⟩
    obtain ⟨up,k,h₁,h₂⟩ := ok
    have bound := h₂.1
    refine ⟨i-(x+p.length),List.mem_filter.mpr ⟨List.mem_range.mpr ?_,?_⟩,by omega⟩
    · unfold slack
      omega
    rw [show x+p.length+(i-(x+p.length))=i by omega]
    exact (criterion _ _ p q h₁.1 h₂.1 up).mp ⟨up,k,h₁,h₂⟩
  have all := together (List.nodup_range (n:=slack)) (ordered p q)
    (fun x => (starts x).length) one
  apply all.transport
  intro t
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  apply List.mem_range.mpr
  obtain ⟨sep,_,k,h₁,h₂⟩ := h
  have hlen := h₂.1
  unfold slack
  omega

end Zodiac.Precedence
