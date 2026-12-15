import Zodiac.Appearances.Single

namespace Zodiac.Appearances

theorem times {α β : Type} (u : List α) (v : List β) (f : α → Int) (g : β → Int) :
    ((u.flatMap fun x => v.map (fun y => f x * g y))).sum =
    sumOver u f * sumOver v g := by
  have left (x : α) : (v.map (fun y => f x * g y)).sum = f x * sumOver v g := by
    induction v with
    | nil => simp [sumOver]
    | cons b v ih => simp [sumOver,Int.mul_add] at ih ⊢; exact ih
  induction u with
  | nil => simp [sumOver]
  | cons a u ih =>
    rw [List.flatMap_cons,List.sum_append,left,ih]
    simp [sumOver,Int.add_mul]

theorem single (r : Record) (f g : Nat → Int) :
    recover (appearances r) f g = value r.1 f * value r.2 g := by
  simp only [recover,appearances,List.map_flatMap,List.map_map,Function.comp_def]
  exact times (picks r.1) (picks r.2) (fun x => f x.length) (fun y => g y.length)

theorem select (rs : List Record) (f g : Nat → Int) (p q : Nat → Bool)
    (first : ∀ xs, value xs f = if p xs.length then 1 else 0)
    (second : ∀ xs, value xs g = if q xs.length then 1 else 0) :
    recover (rs.flatMap appearances) f g =
    ((rs.filter fun r => p r.1.length && q r.2.length).length : Int) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have plus (a b : List Cell) : recover (a ++ b) f g = recover a f g + recover b f g := by
      simp [recover]
    rw [List.flatMap_cons,plus,single,first,second,ih,List.filter_cons]
    cases h : p r.1.length <;> cases i : q r.2.length <;> simp <;> omega

theorem inversion : Inversion := by
  intro rs a b
  exact select rs _ _ (· == a) (· == b)
    (by intro xs; simpa using individual xs a) (by intro xs; simpa using individual xs b)

theorem both : Both := by
  intro rs
  exact select rs _ _ (fun i => decide (0 < i)) (fun i => decide (0 < i))
    (by intro xs; simpa using positive xs) (by intro xs; simpa using positive xs)

end Zodiac.Appearances
