import Zodiac.Connected.Obstruction

namespace Zodiac.Connected

open Rotation Runs Window Inverse
open Forward (Near)
open Whole (phrase reading)

set_option maxRecDepth 32768
set_option maxHeartbeats 94000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {u v w x y z : Word} {i j n : Nat} {a b c : Char}

open Whole (rows literalTable spelled)

def candidate (b : Bool) := if b then "RSEVENINCHESANDFIFTYSEVENRADIANS".toList
  else "THIRTYTWORADIYANSANDAQUARTERINCH".toList

def exampleKey (b : Bool) : Key Char
  | 'N' => 'B'
  | '0' => 'G'
  | 'K' => 'J'
  | c => atPos (candidate b) (z32.idxOf c)

def faulty (b : Bool) := if b then 'O' else 'M'
def order (k : Key Char) (a : Char) := project k a (z32 ++ z13).eraseDups

def verified (k : Key Char) (a : Char) :=
  let cycle := order k a
  cycle.Nodup ∧ List.IsInfix (project k a z13) (copies cycle 4) ∧
    List.IsInfix (project k a z32) (copies cycle 4)

instance (k : Key Char) (a : Char) : Decidable (verified k a) := by
  unfold verified
  infer_instance

theorem ordered (t : alphabetic k) (p : ∀ b ∈ Partial.alphabet, b ≠ a → verified k b)
    (n : c ≠ a) : rotates k c := by
  by_cases g : c ∈ Partial.alphabet
  · obtain ⟨r,s,u⟩ := p c g n
    exact ⟨_,r,⟨4,s⟩,⟨4,u⟩⟩
  have q (w : Word) (s : w ⊆ z13 ++ z32) : project k c w = [] := by
    rw [project,List.filter_eq_nil_iff]
    intro d r
    have no : k d ≠ c := fun eq => g (eq ▸ t d (s r))
    simp [no]
  rw [rotates,q z13 (by simp),q z32 (by simp)]
  exact ⟨[],.nil,⟨0,by decide +kernel⟩,⟨0,by decide +kernel⟩⟩

theorem possibility (b : Bool) : sole (faulty b) (faulty (!b)) := by
  have t : alphabetic (exampleKey b) := by
    unfold alphabetic
    cases b <;> decide +kernel
  have s : simple (exampleKey b) := by
    unfold simple
    cases b <;> decide +kernel
  have g : z32.map (exampleKey b) ∈ rows.flatten := by cases b <;> decide +kernel
  rw [← literalTable] at g
  have d : exampleKey b (faulty b) ≠ exampleKey b (faulty (!b)) := by cases b <;> decide +kernel
  have u : pivot (faulty b) := by cases b <;> decide +kernel
  have v : hit (z32.map (exampleKey b)) (faulty b) = true := by cases b <;> decide +kernel
  refine ⟨exampleKey b,t,s,spelled.mp g,d,violates u v,fun _ h => ordered t ?_ h⟩
  cases b <;> decide +kernel

theorem sharp : Sharp := ⟨possibility true,possibility false⟩

end Zodiac.Connected
