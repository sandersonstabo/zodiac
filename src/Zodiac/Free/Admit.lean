import Zodiac.Free.Regular
import Zodiac.Only.Closest

namespace Zodiac.Free

open Rotation Clues Partial Covering Turns

def mask (r : Nat) (delay : Bool) (a : Char) (c : Char) :=
  decide ((c,a) ∈ marks r ∨ (a = 'S' ∧ c = 'k' ∧ delay = true))

def evaluate (r : Nat) (b : Bool) (a : Char) (s : Word) :=
  (gaps ((deck b).filter (mask r b a)) (s.filter (mask r b a))).sum

def sum (r : Nat) (b : Bool) (a : Char) :=
  if a ∈ restricted then evaluate r b a z13 + evaluate r b a z32 else 0

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem table : ∀ r ∈ starts, ∀ b ∈ [true,false], (b = true → r ≠ 20) →
    (alphabet.map (sum r b)).sum = 4 := by decide +kernel

theorem reduce {k : Key Char} {r : Nat} (h : conforms k r) {a : Char} (ha : a ∈ restricted)
    {s : Word} (scope : s ⊆ stock) :
    project k a s = s.filter (mask r (k 'k' == 'S') a) := by
  apply List.filter_congr
  intro c hc
  unfold mask
  simp only [beq_iff_eq]
  congr 1
  apply propext
  constructor
  · intro ca
    subst a
    rcases h.2.2.2.1 c (scope hc) ha with known|⟨s,rfl,_⟩
    · exact Or.inl known
    exact Or.inr ⟨s,rfl,s⟩
  rintro (pair|⟨rfl,rfl,s⟩)
  · exact h.2.2.1 (c,a) pair
  exact s

theorem computed {k : Key Char} {r : Nat} (h : conforms k r) {a : Char} (ha : a ∈ restricted)
    {s : Word} (scope : s ⊆ stock) :
    skips (schedule k) a s = evaluate r (k 'k' == 'S') a s := by
  unfold skips wheel schedule evaluate
  dsimp only
  rw [reduce h ha (order _).2.1,reduce h ha scope]

theorem admit {k : Key Char} {r : Nat} (h : conforms k r) : realizes k r := by
  have four : both skips (schedule k) = 4 := by
    have extra (hk : (k 'k' == 'S') = true) : r ≠ 20 := by
      have s : k 'k' = 'S' := beq_iff_eq.mp hk
      have rule := h.2.2.2.1 'k' (by decide +kernel)
      rw [s] at rule
      rcases rule (by decide +kernel) with pin|ok
      · intro eq
        rw [eq] at pin
        exact (by decide +kernel : ('k','S') ∉ marks 20) pin
      exact ok.2.2
    have one (a : Char) : skips (schedule k) a z13 + skips (schedule k) a z32 =
        sum r (k 'k' == 'S') a := by
      by_cases restrictedA : a ∈ restricted
      · rw [sum,ite_eq_left restrictedA,computed h restrictedA (by decide +kernel),
          computed h restrictedA (by decide +kernel)]
      rw [sum,ite_eq_right restrictedA,singles h restrictedA,regular h restrictedA]
    rw [both, List.map_congr_left (fun a _ => one a)]
    exact table r h.1 _ (by cases k 'k' == 'S' <;> simp) extra
  obtain ⟨shape,pin⟩ := fixed h
  have miss := (Only.nearest k).2.mpr (Or.inr shape)
  have spot : (r,9) ∈ spots := (by decide +kernel : ∀ q ∈ starts, (q,9) ∈ spots) _ h.1
  exact ⟨_,⟨covers h,spot,pin,Nat.le_of_eq miss⟩,Nat.le_of_eq four⟩

end Zodiac.Free
