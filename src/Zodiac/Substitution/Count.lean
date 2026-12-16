import Zodiac.Substitution.Single

namespace Zodiac.Substitution

theorem noErrors (t : Run) : off t = [] ↔ t.all ok = true := by
  simp [off,List.filter_eq_nil_iff,List.all_eq_true]

theorem letters (t : Run) : exactFit t = if off t = [] then 1 else 0 := by
  simp only [exactFit,noErrors]

theorem boxStep (c : Cell) (t : Run) :
    boxes (c::t) = exactFit t * ways c + (if ok c then 1 else 0) * boxes t := by
  rw [letters]
  have step : off (c::t) = if ok c then off t else c::off t := by
    unfold off
    rw [List.filter_cons]
    cases ok c <;> rfl
  unfold boxes ways
  rw [step]
  cases ok c <;> cases off t with
  | nil => simp
  | cons h tail => cases tail <;> simp

theorem coefficient : Coefficient := by
  intro p hp
  induction p with
  | nil => exact ⟨rfl,rfl⟩
  | cons c t ih =>
    have hc := hp c (by simp)
    obtain ⟨len,cost⟩ := ih fun x hx => hp _ (List.mem_cons_of_mem _ hx)
    constructor
    · rw [attempts,List.length_append,List.length_map,List.length_map,changes hc.1,
        List.length_cons,len]
      omega
    rw [recur hc,boxStep,cost]

theorem product : Product := by
  intro p q
  induction p with
  | nil => simp [show boxes [] = 0 from rfl,show exactFit [] = 1 from rfl]
  | cons c t ih =>
    rw [List.cons_append,exactCons,exactCons,boxStep,boxStep,ih.1,ih.2]
    constructor
    · ac_rfl
    simp only [Nat.add_mul,Nat.mul_add]
    ac_rfl

theorem normalized : Normalized := by
  intro p hp len
  obtain ⟨count,scoreEq⟩ := coefficient p hp
  unfold correct at scoreEq
  simp only [mixture,List.map_append,List.map_replicate,List.length_append,List.length_replicate,
    List.length_map,count,len,List.sum_append,List.sum_replicate_nat,scoreEq,score]
  constructor <;> trivial

end Zodiac.Substitution
