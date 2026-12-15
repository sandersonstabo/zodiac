import Zodiac.Counting.Statements

namespace Zodiac.Counting

variable {α β : Type} {P Q : α → Prop} {m n : Nat}

theorem ndMap {xs : List α} {f : α → β} (h : xs.Nodup)
    (inj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) : (xs.map f).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  exact List.Pairwise.imp_of_mem (fun {_ _} ha hb ne eq => ne (inj _ ha _ hb eq)) h

theorem Size.transport (h : Size P n) (eq : ∀ a, P a ↔ Q a) : Size Q n := by
  obtain ⟨xs,nd,len,all⟩ := h
  exact ⟨xs,nd,len,fun a => (all a).trans (eq a)⟩

theorem Size.unique (h : Size P n) (j : Size P m) : n = m := by
  obtain ⟨xs,nd,rfl,all⟩ := h
  obtain ⟨ys,ny,rfl,also⟩ := j
  exact Nat.le_antisymm
    (nd.length_le_of_subset fun a ha => (also a).mpr ((all a).mp ha))
    (ny.length_le_of_subset fun a ha => (all a).mpr ((also a).mp ha))

theorem Size.empty (none : ∀ x, ¬P x) : Size P 0 :=
  ⟨[],by simp,rfl,fun x => by simp [none x]⟩

theorem Size.single (x : α) : Size (fun y => x = y) 1 :=
  ⟨[x],by simp,rfl,fun a => by simp [eq_comm]⟩

theorem Size.union (h : Size P n) (j : Size Q m) (apart : ∀ x, P x → Q x → False) :
    Size (fun x => P x ∨ Q x) (n+m) := by
  obtain ⟨xs,nd,rfl,all⟩ := h
  obtain ⟨ys,ny,rfl,also⟩ := j
  refine ⟨xs ++ ys,List.nodup_append.mpr ⟨nd,ny,?_⟩,List.length_append,fun x => ?_⟩
  · rintro a ha _ hb rfl
    exact apart a ((all a).mp ha) ((also a).mp hb)
  · rw [List.mem_append,all,also]

theorem Size.image (h : Size P n) (f : α → β)
    (inj : ∀ a, P a → ∀ b, P b → f a = f b → a = b) :
    Size (fun y => ∃ x, P x ∧ f x = y) n := by
  obtain ⟨xs,nd,rfl,all⟩ := h
  refine ⟨xs.map f,ndMap nd (fun a ha b hb =>
    inj a ((all a).mp ha) b ((all b).mp hb)),by simp,fun y => ?_⟩
  simp only [List.mem_map,all]

theorem Size.diff (h : Size P n) (j : Size Q m) (sub : ∀ x, Q x → P x) :
    Size (fun x => P x ∧ ¬Q x) (n-m) := by
  classical
  obtain ⟨xs,nd,rfl,all⟩ := h
  let f := fun a => decide (Q a)
  have count : Size Q (xs.filter f).length := by
    refine ⟨xs.filter f,List.filter_sublist.nodup nd,rfl,fun x => ?_⟩
    simp [f,all]
    exact sub x
  have hm := count.unique j
  have split := (List.filter_append_perm f xs).length_eq
  rw [List.length_append] at split
  exact ⟨xs.filter (fun x => !f x),List.filter_sublist.nodup nd,by omega,
    fun x => by simp [all,f]⟩

theorem Size.sum {xs : List α} (nd : xs.Nodup) (B : α → β → Prop) (f : α → Nat)
    (parts : ∀ x ∈ xs, Size (B x) (f x))
    (apart : ∀ a ∈ xs, ∀ b ∈ xs, ∀ y, B a y → B b y → a = b) :
    Size (fun y => ∃ x ∈ xs, B x y) (xs.map f).sum := by
  induction xs with
  | nil => exact Size.empty (fun y => by simp)
  | cons a t ih =>
    obtain ⟨no,nt⟩ := List.nodup_cons.mp nd
    have tail := ih nt (fun x hx => parts x (by simp [hx]))
      (fun x hx y hy => apart x (by simp [hx]) y (by simp [hy]))
    have head := parts a (by simp)
    have add := head.union tail (by
      rintro y ha ⟨b,hb,hy⟩
      have eq := apart a (by simp) b (by simp [hb]) y ha hy
      exact no (eq ▸ hb))
    rw [List.map_cons,List.sum_cons]
    exact add.transport (fun y => by simp)

theorem Size.constant {xs : List α} (nd : xs.Nodup) (B : α → β → Prop)
    (parts : ∀ x ∈ xs, Size (B x) n)
    (apart : ∀ a ∈ xs, ∀ b ∈ xs, ∀ y, B a y → B b y → a = b) :
    Size (fun y => ∃ x ∈ xs, B x y) (xs.length * n) := by
  have total := Size.sum nd B (fun _ => n) parts apart
  have eq : (xs.map (fun _ => n)).sum = xs.length * n := by
    clear total parts apart nd
    induction xs with
    | nil => simp
    | cons _ _ ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  rw [eq] at total
  exact total

end Zodiac.Counting
