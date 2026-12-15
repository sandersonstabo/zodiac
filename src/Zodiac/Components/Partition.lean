import Zodiac.Components.Covers

namespace Zodiac.Components

theorem additive : Additive := by
  intro α ι σ terms scope side owner cost x y depends inside
  induction terms with
  | nil => simp
  | cons t ts ih =>
    have tail := ih (fun u hu => depends u (List.mem_cons_of_mem _ hu))
      (fun u hu => inside u (List.mem_cons_of_mem _ hu))
    have agree := inside t (List.mem_cons_self ..)
    cases e : owner t with
    | false =>
      have one : cost t (mosaic side x y) = cost t y := by
        apply depends t (List.mem_cons_self ..)
        intro i hi
        simp [mosaic,agree i hi,e]
      simp only [List.map_cons,List.sum_cons,one,tail,List.filter_cons,e,Bool.not_false,
        Bool.false_eq_true, ↓reduceIte,Nat.add_left_comm]
    | true =>
      have one : cost t (mosaic side x y) = cost t x := by
        apply depends t (List.mem_cons_self ..)
        intro i hi
        simp [mosaic,agree i hi,e]
      simp [e,one,tail,Nat.add_assoc]

theorem prune : Prune := by
  intro α k cost lower a kept sub valid enough
  refine ⟨sub, fun x hx => ?_⟩
  by_cases yes : kept x
  · exact Or.inl yes
  right
  exact (enough x hx yes).mono fun _ h => ⟨h.1,Nat.le_trans h.2 (valid x hx)⟩

end Zodiac.Components
