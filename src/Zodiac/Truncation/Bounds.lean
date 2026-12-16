import Zodiac.Truncation.Statements

namespace Zodiac.Truncation

variable {α V A : Type}

theorem outside {eligible : α → Prop} {cs : List (Component α)}
    (h : certified eligible cs) {x : α} (hx : eligible x) (ho : ¬listed cs x) :
    mixture cs x ≤ limit cs := by
  induction cs with
  | nil => simp [mixture, limit]
  | cons c cs ih =>
    have hc : c.mass x ≤ c.limit := h c (by simp) x hx (fun ht => ho ⟨c,by simp,ht⟩)
    have tail : certified eligible cs := fun d hd => h d (List.mem_cons_of_mem _ hd)
    have notIn : ¬listed cs x := by
      rintro ⟨d,hd,ht⟩
      exact ho ⟨d,List.mem_cons_of_mem _ hd,ht⟩
    simp only [mixture,limit,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hc) (ih tail notIn)

theorem listCutoff : ListCutoff := by
  intro A eligible cs xs cert partialRank passed
  have visible : ∀ x ∈ xs, ∀ y, eligible y → mixture cs x ≤ mixture cs y → listed cs y := by
    intro x hx y hy better
    apply Classical.byContradiction
    intro hidden
    exact (Nat.not_le_of_gt (passed x hx)) (Nat.le_trans better (outside cert hy hidden))
  obtain ⟨nd,srt,valid,inside⟩ := partialRank
  refine ⟨⟨nd,srt,fun a ha => (valid a ha).1,?_⟩,visible⟩
  intro a ha b hb no
  rcases Nat.le_total (mixture cs b) (mixture cs a) with done | better
  · exact done
  exact inside a ha b ⟨hb,visible a ha b hb better⟩ no

theorem approximation : Approximation := by
  intro A cs m k x h
  induction cs with
  | nil => simp [mixture,totalWeight]
  | cons c cs ih =>
    have tail := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    obtain ⟨a,b⟩ := h c (by simp)
    have left := Nat.mul_le_mul_left c.weight a
    have right := Nat.mul_le_mul_left c.weight b
    simp only [mixture,totalWeight,List.map_cons,List.sum_cons,Nat.add_mul,Nat.mul_add] at left right tail ⊢
    omega

theorem choose (alphabet : List A) (p : V → Option A) (k : V → A)
    (h : covers alphabet p k) (s : Symbol V A) :
    observe k s ∈ choices alphabet p s := by
  cases s with
  | inr a => simp [choices,observe]
  | inl v =>
    cases hv : p v with
    | none => simpa [choices,observe,hv] using h.1 v
    | some a => simp [choices,observe,hv,h.2 v a hv]

theorem member (alphabet : List A) (p : V → Option A) (k : V → A)
    (h : covers alphabet p k) (w : List (Symbol V A)) :
    w.map (observe k) ∈ completions alphabet p w := by
  induction w with
  | nil => simp [completions]
  | cons s w ih =>
    rw [completions]
    exact List.mem_flatMap.mpr ⟨_,choose alphabet p k h s,List.mem_map.mpr ⟨_,ih,rfl⟩⟩

theorem price (alphabet : List A) (p : V → Option A) (k : V → A)
    (h : covers alphabet p k) (f : Factor V A) :
    f.score (f.pattern.map (observe k)) ≤ high alphabet p f := by
  have m : f.score (f.pattern.map (observe k)) ∈ (completions alphabet p f.pattern).map f.score :=
    List.mem_map.mpr ⟨_,member alphabet p k h f.pattern,rfl⟩
  have nonempty := List.ne_nil_of_mem m
  rw [high,List.max?_eq_some_max nonempty,Option.getD_some]
  exact List.le_max_of_mem m

theorem branchBound : BranchBound := by
  intro V A alphabet p fs k h
  suffices step : score k fs ≤ upper alphabet p fs from
    ⟨step,fun _ next => Int.lt_of_le_of_lt step next⟩
  induction fs with
  | nil => simp [score,upper]
  | cons f fs ih =>
    simp only [score,upper,List.map_cons,List.sum_cons]
    exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left (price alphabet p k h f) (Int.natCast_nonneg _)) ih

theorem fixed (alphabet : List A) (k : V → A) (w : List (Symbol V A)) :
    completions alphabet (fun v => some (k v)) w = [w.map (observe k)] := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    cases s <;> simp [completions,choices,ih,observe]

theorem exactBound : ExactBound := by
  intro V A alphabet k fs
  have exactFactor (f : Factor V A) :
      high alphabet (fun v => some (k v)) f = f.score (f.pattern.map (observe k)) := by
    rw [high,fixed]
    rfl
  simp only [upper,score,exactFactor]

end Zodiac.Truncation
