import Zodiac.Marginal.Forward

namespace Zodiac.Marginal

variable {α : Type}

theorem headMoment (p : Distribution α) (s : α) (m : Nat) (w : α → Nat) :
    moment ((s,m) :: p) w = m * w s + moment p w := by simp [moment]

theorem addMoment [DecidableEq α] (p : Distribution α) (s : α) (m : Nat) (w : α → Nat) :
    moment (add s m p) w = m * w s + moment p w := by
  induction p with
  | nil => simp [moment,add]
  | cons x xs ih =>
    rcases x with ⟨y,n⟩
    by_cases h : s = y
    · simp [add,h,headMoment,Nat.add_mul,Nat.add_assoc]
    · simp [add,h,headMoment,ih,Nat.add_left_comm]

theorem collectMoment [DecidableEq α] (p : Distribution α) (w : α → Nat) :
    moment (collect p) w = moment p w := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨s,m⟩
    rw [collect,addMoment,ih,headMoment]

theorem scaleMoment (p : Distribution α) (m : Nat) (w : α → Nat) :
    moment (p.map fun (y,n) => (y,m*n)) w = m * moment p w := by
  induction p with
  | nil => simp [moment]
  | cons x xs ih =>
    rcases x with ⟨s,n⟩
    simp only [List.map_cons,headMoment,ih,Nat.mul_add,Nat.mul_assoc]

theorem appendMoment (p q : Distribution α) (w : α → Nat) :
    moment (p ++ q) w = moment p w + moment q w := by simp [moment,List.sum_append]

theorem extendMoment (p : Distribution α) (t : Transition α) (w : α → Nat) :
    moment (extendStates p t) w = moment p (fun s => moment (t s) w) := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨s,m⟩
    rw [headMoment,← ih,← scaleMoment,← appendMoment]
    rfl

theorem stateReduction : StateReduction := by
  intro α _ p ts w
  induction ts generalizing p with
  | nil => rfl
  | cons t ts ih =>
    rw [forward,ih,collectMoment,extendMoment,paths]

theorem exchangeMoment (p : Distribution α) (w z : α → Nat) :
    moment (Reweighted p w) z = moment (Reweighted p z) w := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨s,m⟩
    unfold Reweighted at *
    simp only [List.map_cons,headMoment,ih]
    rw [Nat.mul_right_comm]

theorem evidence : Evidence := by
  intro α p signs matchScore
  unfold Raises
  rw [exchangeMoment p signs matchScore,Nat.mul_comm (moment p matchScore) (moment p signs)]

end Zodiac.Marginal
