import Zodiac.Planting.Sums

namespace Zodiac.Planting

variable {α : Type} [DecidableEq α] {u m : List α} {draws : List (α → α)} {h : Nat}

theorem image {g : α → α} (d : Design u m draws h) (mem : g ∈ draws) :
    (m.map g).Nodup ∧ m.map g ⊆ u := by
  have perm := d.permutes _ mem
  have nd := perm.nodup_iff.mpr d.distinct
  constructor
  · rw [List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {_ _} ha hb diff e =>
      diff (injection nd (d.subset ha) (d.subset hb) e)) d.unique
  intro y hy
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp hy
  exact perm.subset (List.mem_map.mpr ⟨x,d.subset hx,eq⟩)

theorem pointwise {g : α → α} (d : Design u m draws h) (mem : g ∈ draws) (t : α) :
    mass m (fun x => if mapsTo g x t then 1 else 0) =
    if accepts m g t then 1 else 0 := by
  have count := single (image d mem).1 t 1
  simpa [mass,Function.comp_def,mapsTo,accepts] using count

theorem restricted (nu : u.Nodup) (nm : m.Nodup) (inc : m ⊆ u) (w : α → Nat) :
    mass u (fun t => if t ∈ m then w t else 0) = mass m w := by
  let f := fun t a => if a=t then w t else 0
  have lhs : mass u (fun t => if t ∈ m then w t else 0) = mass u (fun t => mass m (f t)) :=
    same (fun t _ => (single nm t (w t)).symm)
  rw [lhs,commute]
  apply same
  intro a ha
  have one := single nu a (w a)
  rw [ite_eq_left (inc ha)] at one
  rw [← one]
  apply same
  intro t _
  by_cases eq : t=a
  · simp [f,eq]
  simp [f,eq,Ne.symm eq]

theorem actual {g : α → α} (d : Design u m draws h) (mem : g ∈ draws) (w : α → Nat) :
    planted u m w g = mass (m.map g) w := by
  obtain ⟨nd,sub⟩ := image d mem
  simpa only [planted,accepts,decide_eq_true_eq] using restricted d.distinct nd sub w

theorem frequency (d : Design u m draws h) (t : α) (inside : t ∈ u) :
    (compatible m t draws).length = m.length*h := by
  let f := fun g x => if mapsTo g x t then 1 else 0
  have eq : mass draws (fun g => mass m (f g)) = mass draws (fun g => if accepts m g t then 1 else 0) :=
    same (fun _ hg => pointwise d hg t)
  rw [filtered,Nat.mul_one,commute] at eq
  rw [compatible,← eq]
  apply constant
  intro x hx
  unfold f
  rw [filtered,Nat.mul_one]
  exact d.balanced _ (d.subset hx) t inside

end Zodiac.Planting
