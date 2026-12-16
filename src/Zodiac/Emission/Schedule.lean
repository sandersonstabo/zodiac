import Zodiac.Emission.Law

namespace Zodiac.Emission

abbrev Fraction := Nat × Nat

def combine (x y : Fraction) : Fraction := (x.1 * y.1,x.2 * y.2)

def increment (before after : Fraction) : Fraction :=
  (after.1 * before.2,after.2 * before.1)

def replay (old : Fraction) : List Fraction → Fraction
  | [] => (1,1)
  | y::ys => combine (increment old y) (replay y ys)

def EqualValue (x y : Fraction) := x.1 * y.2 = y.1 * x.2

def Defined (x : Fraction) := 0 < x.1 ∧ 0 < x.2

def Recomputation : Prop :=
  ∀ (initial : Fraction) (history : List Fraction),
    Defined initial → (∀ x ∈ history, Defined x) →
    Defined (replay initial history) ∧
      EqualValue (combine initial (replay initial history)) (history.getLastD initial)

theorem recomputation : Recomputation := by
  intro initial history
  induction history generalizing initial with
  | nil =>
    intro _ _
    simp [Defined, replay, EqualValue, combine]
  | cons y ys ih =>
    intro h hrest
    have hy := hrest y (.head _)
    obtain ⟨hr,eq⟩ := ih y hy (fun x hx => hrest x (.tail _ hx))
    constructor
    · exact ⟨Nat.mul_pos (Nat.mul_pos hy.1 h.2) hr.1, Nat.mul_pos (Nat.mul_pos hy.2 h.1) hr.2⟩
    · have last : (y :: ys).getLastD initial = ys.getLastD y := by cases ys <;> rfl
      rw [last]
      unfold EqualValue at *
      simp only [replay, combine, increment] at *
      calc
        _ = initial.1 * initial.2 *
          (y.1 * (replay y ys).1 * (ys.getLastD y).2) := by ac_rfl
        _ = _ := by rw [eq]; ac_rfl

end Zodiac.Emission
