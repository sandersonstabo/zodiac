import Zodiac.Copied.Domains

namespace Zodiac.Copied

open Rotation Runs Window Inverse
open Forward (Near clean fill edits)
open Whole (phrase masks guess)
open Exempt (value)

set_option maxRecDepth 32768
set_option maxHeartbeats 90000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {m u v w x y z : Word} {i j n : Nat} {a b c : Char}

variable {q : Choice}

theorem conforms (t : ∀ c ∈ z13 ++ z32, k c = assignment q c) (m : c ∈ z13 ++ z32)
    (p : c ∈ repaired) : k c = witnessKey c :=
  (t c m).trans (observed _ _ p)

theorem typed (h : allowed q) (t : ∀ c ∈ z13 ++ z32, k c = assignment q c) : alphabetic k := by
  intro c m
  rcases sites c m with r|rfl|rfl|rfl
  · have u : ∀ c ∈ repaired, witnessKey c ∈ Partial.alphabet := by decide +kernel
    rw [conforms t m r]
    exact u _ r
  · rw [t _ m]
    exact (by decide +kernel : 'O'::spare ⊆ Partial.alphabet) h.1
  · rw [t _ m]
    exact (by decide +kernel : spare ⊆ Partial.alphabet) h.2.1
  rw [t _ m]
  exact (by decide +kernel : alternatives ⊆ Partial.alphabet) h.2.2.1

def trial (a : Char) (f g r : Bool) : Key Char :=
  assignment (if f then a else ' ',if g then a else ' ',if r then a else ' ')

def valid (k : Key Char) (a : Char) :=
  let d := project k a (repaired ++ z13).eraseDups
  d.Nodup ∧ List.IsInfix (project k a z13) (copies d 4) ∧
    List.IsInfix (project k a repaired) (copies d 4)

instance (k : Key Char) (a : Char) : Decidable (valid k a) := by
  unfold valid
  infer_instance

theorem verified : ∀ a ∈ Partial.alphabet,
    ∀ f ∈ [true,false], ∀ g ∈ [true,false], ∀ r ∈ [true,false],
    (f → a ∈ 'O'::spare) → (g → a ∈ spare) → (r → a ∈ alternatives) →
    (f → ¬ g) → (g → ¬ r) → valid (trial a f g r) a := by decide +kernel

theorem trialValid (h : allowed q) (u : a ∈ Partial.alphabet) :
    valid (trial a (q.1 == a) (q.2.1 == a) (q.2.2 == a)) a := by
  have b (t : Bool) : t ∈ [true,false] := by cases t <;> simp
  apply verified _ u _ (b _) _ (b _) _ (b _)
  · exact fun e => eq_of_beq e ▸ h.1
  · exact fun e => eq_of_beq e ▸ h.2.1
  · exact fun e => eq_of_beq e ▸ h.2.2.1
  · exact fun e r => h.2.2.2.1 ((eq_of_beq e).trans (eq_of_beq r).symm)
  exact fun e r => h.2.2.2.2 ((eq_of_beq e).trans (eq_of_beq r).symm)

end Zodiac.Copied
