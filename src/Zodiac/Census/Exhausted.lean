import Zodiac.Census.Cases

namespace Zodiac.Census

open Rotation Runs Counting Window Inverse Terms Projection Amend Omission
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

def exhausted (extend : Bool) : Sheet := ⟨demands,emptyH false extend⟩
def leaves (extend : Bool) : Sheet :=
  ⟨(false,'O') :: demands,avoid (true,'O') (emptyH false extend)⟩

theorem countDrained : Measured drained ⟨137088,14112,0,0⟩ := by
  apply original exhausted (by decide +kernel)
  intro p e k
  simp only [exhausted,allRequired,restrictedToRaw]

theorem countEscape : Measured escape ⟨2592,0,0,0⟩ := by
  apply original leaves (by decide +kernel)
  intro p e k
  simp only [leaves,requireAll,allRequired,absentRoot,escape,← restrictedToRaw]
  grind

theorem countStuck : Measured stuck ⟨134496,14112,0,0⟩ := by
  apply (countDrained.sub countEscape (fun _ _ _ h => h.1)).cast
  intro p e k
  have eq : signs.map k = root k ++ [k 'M',k '['] := rfl
  have sep : 'O' ∉ root k ∧ 'O' ∈ signs.map k ↔ (k 'M' = 'O' ∨ k '[' = 'O') ∧ 'O' ∉ root k := by
    rw [eq]
    simp
    grind
  unfold escape stuck
  rw [sep]
  constructor
  · rintro ⟨d,notBoth⟩
    have no (h : k 'M' = 'O' ∨ k '[' = 'O') :=
      notBoth ⟨d,h,(Form.zeroOrOne d.1.1 _ h).2⟩
    exact ⟨d,fun m => no (.inl m),fun m => no (.inr m)⟩
  grind

end Zodiac.Census
