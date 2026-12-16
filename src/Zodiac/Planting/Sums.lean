import Zodiac.Planting.Statements

namespace Zodiac.Planting

variable {α β : Type}

theorem same {x : List α} {f g : α → Nat} (agree : ∀ a ∈ x, f a = g a) :
    mass x f = mass x g := by
  unfold mass
  rw [List.map_inj_left.mpr agree]

theorem constant {x : List α} {f : α → Nat} {n : Nat} (h : ∀ a ∈ x, f a = n) :
    mass x f = x.length * n := by
  induction x with
  | nil => simp [mass]
  | cons a t ih =>
    specialize ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    unfold mass at *
    simp [h a (by simp),ih,Nat.add_mul,Nat.add_comm]

theorem plus (x : List α) (f g : α → Nat) :
    mass x (fun a => f a + g a) = mass x f + mass x g := by
  induction x with
  | nil => simp [mass]
  | cons a t ih =>
    unfold mass at *
    simp only [List.map_cons,List.sum_cons,ih]
    omega

theorem commute (x : List α) (y : List β) (f : α → β → Nat) :
    mass x (fun a => mass y (f a)) = mass y (fun b => mass x (fun a => f a b)) := by
  induction x with
  | nil =>
    change 0 = mass y (fun _ => 0)
    rw [constant (n:=0) (by simp),Nat.mul_zero]
  | cons a t ih =>
    change mass y (f a) + mass t (fun a => mass y (f a)) =
      mass y (fun b => f a b + mass t (fun c => f c b))
    rw [ih,plus]

theorem scale (x : List α) (w : α → Nat) (k : Nat) :
    mass x (fun t => k*w t) = k*mass x w := by
  induction x with
  | nil => simp [mass]
  | cons a t ih =>
    unfold mass at *
    simp [Nat.mul_add,ih]

theorem filtered (x : List α) (p : α → Bool) (k : Nat) :
    mass x (fun a => if p a then k else 0) = (x.filter p).length * k := by
  induction x with
  | nil => simp [mass]
  | cons a t ih =>
    unfold mass at *
    cases h : p a <;> simp [h,ih,Nat.add_mul,Nat.add_comm]

theorem single [DecidableEq α] {x : List α} (nd : x.Nodup) (t : α) (k : Nat) :
    mass x (fun a => if a = t then k else 0) = if t ∈ x then k else 0 := by
  induction x with
  | nil => simp [mass]
  | cons a s ih =>
    obtain ⟨off,rest⟩ := List.nodup_cons.mp nd
    specialize ih rest
    unfold mass at *
    by_cases eq : a = t
    · subst a
      simp [ih,off]
    simp [eq,Ne.symm eq,ih]

theorem injection {u : List α} {g : α → β} (nd : (u.map g).Nodup)
    {x y : α} (a : x ∈ u) (b : y ∈ u) (eq : g x = g y) : x=y := by
  induction u with
  | nil => contradiction
  | cons v u ih =>
    obtain ⟨off,rest⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp a with rfl|ax <;> rcases List.mem_cons.mp b with rfl|by'
    · rfl
    · exact False.elim (off (List.mem_map.mpr ⟨_,by',eq.symm⟩))
    · exact False.elim (off (List.mem_map.mpr ⟨_,ax,eq⟩))
    exact ih rest ax by'

end Zodiac.Planting
