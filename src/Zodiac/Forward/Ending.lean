import Zodiac.Forward.Mask

namespace Zodiac.Forward

open Rotation Runs Counting Window Inverse Terms
open Grammar (Expr choices term)

set_option maxRecDepth 8192
set_option maxHeartbeats 94000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend : Bool} {u v w x y z : Word} {i j n : Nat} {a b : Char}
variable {q p : Expr} {d : String}

def ending (d b : Bool) : Word :=
  (if d then "INCH" else "RADIAN").toList ++
    if b then (if d then "ES" else "S").toList else []

theorem firstForm (q : Expr) : front q = q.1.toList ++ ending false q.2 :=
  List.append_assoc ..

theorem lastForm (d : String) (p : Expr) :
    tail d p = (d.toList ++ p.1.toList) ++ ending true p.2 := by
  simp only [tail,term,ending,List.append_assoc]

theorem nearEnd (h : Near (u ++ v) w) (ne : v ≠ []) :
    (∃ t, Near v t ∧ w = u ++ t) ∨
    ∃ r, w = r ++ v.tail ∧ u.length ≤ r.length := by
  rcases pieces h with ⟨t,g,rfl⟩|⟨t,g,rfl⟩|⟨l,r,a,b,rfl,rfl,rfl⟩
  · cases v with
    | nil => exact (ne rfl).elim
    | cons c v =>
      right
      have n := lengths g
      exact ⟨t ++ [c],by rw [List.append_assoc]; rfl,by simpa using n.1⟩
  · exact .inl ⟨t,g,rfl⟩
  · right
    refine ⟨l ++ [b,a],by rw [List.append_assoc]; rfl,?_⟩
    simp

theorem singulars (g : Bool) (b : Bool) : clean (ending g b) ∧ ending g b ≠ [] := by
  cases g <;> cases b <;> unfold clean <;> decide +kernel

theorem decompose {g b : Bool} (h : Near (u ++ ending g b) w)
    (inv : ¬ ∃ r, w = r ++ (ending g b).tail ∧ u.length ≤ r.length) :
    ∃ m ∈ edits (ending g b), ∃ a, w = u ++ fill m a := by
  obtain ⟨t,n,rfl⟩ := (nearEnd h (singulars g b).2).resolve_right inv
  obtain ⟨m,hm,c,rfl⟩ := encode n (singulars g b).1
  exact ⟨m,hm,c,rfl⟩

def allowed (w : Word) (i : Nat) :=
  i+w.length ≤ 32 ∧ testMask w i

instance (w : Word) (i : Nat) : Decidable (allowed w i) := by
  unfold allowed
  infer_instance

theorem validMask (s : simultaneous pad extend x y) (h : Terms.position y (fill w a) i) :
    allowed w i := by
  exact ⟨by simpa [fill] using h.1, maskOk (Grammar.lowerBand s h)⟩

end Zodiac.Forward
