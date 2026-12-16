import Zodiac.Visible.Exhaustion

namespace Zodiac.Visible

theorem calibration : Calibration := by
  intro α s score n
  generalize he : tail s score n = t
  cases h : (t.map score).min? with
  | none =>
    have hem := List.min?_eq_none_iff.mp h
    have : t = [] := by simpa using hem
    simp [this]
  | some m =>
    obtain ⟨hm,lo⟩ := List.min?_eq_some_iff.mp h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    have sub : t.Sublist s := by rw [← he]; exact List.filter_sublist
    have hb : rank s score a ≤ n := by
      rw [← he] at ha
      exact of_decide_eq_true (List.mem_filter.mp ha).2
    have eq : (t.filter fun b => decide (score a ≤ score b)) = t := by
      refine List.filter_eq_self.mpr fun b h' => decide_eq_true ?_
      exact lo _ (List.mem_map.mpr ⟨b,h',rfl⟩)
    have bound := sub.filter (fun b => decide (score a ≤ score b))
    rw [eq] at bound
    exact Nat.le_trans bound.length_le hb

theorem unionBound {α : Type} (p q : α → Bool) (s : List α) :
    (s.filter fun x => p x || q x).length ≤ (s.filter p).length + (s.filter q).length := by
  induction s with
  | nil => simp
  | cons a l ih =>
    cases hp : p a <;> cases hq : q a <;> simp [hp,hq] <;> omega

theorem family : Family := by
  intro α s scores n
  induction scores with
  | nil => simp
  | cons g l ih =>
    have h := unionBound (fun v => decide (rank s g v ≤ n))
      (fun v => l.any fun f => decide (rank s f v ≤ n)) s
    have h' := Nat.le_trans h (Nat.add_le_add (calibration α s g n) ih)
    simpa only [List.any_cons,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm n] using h'

end Zodiac.Visible
