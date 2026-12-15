import Zodiac.Counting.Size

namespace Zodiac.Counting

variable {α β : Type}

def cartesian (xs : List α) (ys : List β) :=
  xs.flatMap fun x => ys.map (x,·)

theorem cartesianMem (xs : List α) (ys : List β) (p : α × β) :
    p ∈ cartesian xs ys ↔ p.1 ∈ xs ∧ p.2 ∈ ys := by
  rcases p with ⟨x,y⟩
  simp [cartesian]

theorem cartesianNd {xs : List α} {ys : List β} (hx : xs.Nodup) (hy : ys.Nodup) :
    (cartesian xs ys).Nodup := by
  rw [cartesian,List.Nodup,List.pairwise_flatMap]
  constructor
  · intro a _
    exact ndMap hy (fun _ _ _ _ eq => (Prod.mk.inj eq).2)
  · apply List.Pairwise.imp _ hx
    intro a b ne x hx y hy eq
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    exact ne (Prod.mk.inj eq).1

theorem cartesianLen (xs : List α) (ys : List β) : (cartesian xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [cartesian]
  | cons x xs ih =>
    unfold cartesian at *
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem Size.prod {P : α → Prop} {Q : β → Prop} {n m : Nat} (a : Size P n) (b : Size Q m) :
    Size (fun p : α × β => P p.1 ∧ Q p.2) (n*m) := by
  obtain ⟨xs,nd,rfl,f⟩ := a
  obtain ⟨ys,ne,rfl,g⟩ := b
  exact ⟨cartesian xs ys,cartesianNd nd ne,cartesianLen _ _,fun p => by rw [cartesianMem,f,g]⟩

end Zodiac.Counting
