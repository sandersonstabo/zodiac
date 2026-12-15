import Zodiac.Separators.Statements

namespace Zodiac.Separators

open Rotation

variable {α : Type} [DecidableEq α]

theorem retained (c : Char) (k : Key α) (a : α) (xs : Word) :
    project (apart c k) (some a) xs = project k a (strip c xs) := by
  unfold project strip
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  by_cases eq : x = c <;> simp [apart,eq]

theorem marker (c : Char) (k : Key α) (xs : Word) :
    ∃ n, project (apart c k) none xs = copies [c] n := by
  induction xs with
  | nil => exact ⟨0,rfl⟩
  | cons x xs ih =>
    obtain ⟨n,h⟩ := ih
    by_cases eq : x = c
    · refine ⟨n+1,?_⟩
      subst x
      simp [project,copies,List.replicate_succ,apart] at h ⊢
      exact h
    · refine ⟨n,?_⟩
      simp [project,apart,eq] at h ⊢
      exact h

theorem privateCycle : Private := by
  intro β d c k
  constructor
  · intro valid a
    simpa only [retained] using valid (some a)
  · intro good a
    cases a with
    | none =>
      obtain ⟨n,left⟩ := marker c k z13
      obtain ⟨m,right⟩ := marker c k z32
      rw [left,right]
      exact ⟨[c], by simp, ⟨n,[],[],by simp⟩, ⟨m,[],[],by simp⟩⟩
    | some y =>
      rw [retained,retained]
      exact good y

theorem ten : strip '0' z13 = ['A','E','N','z','K','M','[','N','A','M'] := by decide +kernel

theorem characterization : Characterization := by
  intro w
  constructor
  · rintro ⟨k,rfl⟩
    rw [ten]
    exact ⟨k 'A',k 'E',k 'N',k 'z',k 'K',k 'M',k '[',rfl⟩
  · rintro ⟨a,b,c,d,e,f,g,rfl⟩
    refine ⟨fun s => if s = 'A' then a else if s = 'E' then b else if s = 'N' then c
      else if s = 'z' then d else if s = 'K' then e else if s = 'M' then f else g,?_⟩
    rw [ten]
    rfl

end Zodiac.Separators
