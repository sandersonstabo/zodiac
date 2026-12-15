import Zodiac.Spacing.Statements

namespace Zodiac.Spacing

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem choices (s : Site) :
    substitutions s = if s.2.isNone then 25 else if agrees s then 0 else 1 := by
  rcases s with ⟨a,_ | b⟩
  · exact (show ∀ i : Fin 26, substitutions (i,none) = 25 by decide +kernel) a
  exact (show ∀ i j : Fin 26, substitutions (i,some j) = if agrees (i,some j) then 0 else 1
      by decide +kernel) a b

theorem emission : Emission := by
  intro ts
  induction ts with
  | nil => rfl
  | cons s rest ih =>
    simp only [countSites,Counts.mk.injEq] at ih
    simp only [countSites,earlier,changed,choices,Counts.mk.injEq,ih.1,ih.2]
    unfold differences gaps at *
    simp only [List.filter_cons]
    have valid : s.2.isNone = true → agrees s := by
      simp [agrees]
      grind
    by_cases same : agrees s <;> by_cases free : s.2.isNone = true <;>
      simp [same,free] <;> grind

theorem join : Join := by
  intro left right
  induction left with
  | nil => simp [countSites,append,earlier,changed]
  | cons t ts ih =>
    simp only [countSites,append,Counts.mk.injEq] at ih
    simp only [List.cons_append,countSites,earlier,changed,append,ih.1,ih.2,Counts.mk.injEq]
    constructor <;> grind

theorem hidden : Hidden := by
  intro ts h
  have empty : differences ts = 0 := by
    induction ts with
    | nil => rfl
    | cons s ts ih =>
      unfold gaps at h ih
      rw [List.filter_cons] at h
      split at h
      · rename_i ok
        have good : agrees s := Or.inl (by simpa using ok)
        have := ih (by simpa using h)
        simpa [differences,good] using this
      have := List.length_filter_le (fun s : Site => s.2.isNone) ts
      simp at h
      omega
  rw [emission,empty,h]
  simp [score]
  omega

theorem marginal : Marginal := by
  intro k hidden eligible
  induction eligible with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons,List.foldr_cons,score,add] at ih ⊢
    grind

end Zodiac.Spacing
