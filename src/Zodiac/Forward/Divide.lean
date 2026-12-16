import Zodiac.Forward.Statements

namespace Zodiac.Forward

open Rotation Runs Counting Window Inverse Terms
open Grammar (Expr choices term)

set_option maxRecDepth 8192
set_option maxHeartbeats 94000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend : Bool} {u v w x y z : Word} {i j n : Nat} {a b : Char}
variable {q p : Expr} {d : String}

def seam (u v w : Word) :=
  ∃ l r : Word, ∃ a b : Char, u = l ++ [a] ∧ v = b::r ∧ w = l ++ b::a::r

def divide (u v w : Word) :=
  (∃ t, Near u t ∧ w = t ++ v) ∨ (∃ t, Near v t ∧ w = u ++ t) ∨ seam u v w

theorem keepLeft (h : divide u v w) (c : Char) : divide (c::u) v (c::w) := by
  rcases h with ⟨t,n,rfl⟩|⟨t,n,rfl⟩|⟨l,r,a,b,rfl,rfl,rfl⟩
  · exact .inl ⟨_,.keep c n,rfl⟩
  · exact .inr (.inl ⟨_,n,rfl⟩)
  exact .inr (.inr ⟨c::l,r,a,b,rfl,rfl,rfl⟩)

theorem pieces (h : Near (u ++ v) w) : divide u v w := by
  induction u generalizing w with
  | nil =>
    rw [List.nil_append] at h
    exact .inr (.inl ⟨_,h,rfl⟩)
  | cons c tail ih =>
    rw [List.cons_append] at h
    generalize eq : tail ++ v = l at h
    cases h with
    | keep _ e =>
      rw [← eq] at e
      exact keepLeft (ih e) c
    | replace _ b _ =>
      rw [← eq]
      exact .inl ⟨_,.replace c b tail,rfl⟩
    | «omit» =>
      rw [← eq]
      exact .inl ⟨_,.omit c tail,rfl⟩
    | add a _ =>
      rw [← eq]
      exact .inl ⟨_,.add a (c::tail),rfl⟩
    | reverse _ b r =>
      cases tail with
      | nil =>
        rw [List.nil_append] at eq
        exact .inr (.inr ⟨[],r,c,b,rfl,eq,rfl⟩)
      | cons a t =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        exact .inl ⟨_,.reverse c a t,rfl⟩

theorem lengths (h : Near u v) :
    u.length ≤ v.length + 1 ∧ v.length ≤ u.length + 1 := by
  induction h <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem splitPos (h : Terms.position y (u ++ v) i) :
    Terms.position y u i ∧ Terms.position y v (i+u.length) := by
  have g : Terms.position y ([] ++ u ++ v) i := h
  have f : Terms.position y (u ++ v ++ []) i := by simpa
  exact ⟨Grammar.core g,Grammar.core f⟩

end Zodiac.Forward
