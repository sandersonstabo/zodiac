import Zodiac.Competition.Statements

namespace Zodiac.Competition

open Rotation Partial Covering Clues

theorem folded (a b c d e f g : Char) (k : Key Char) :
    charges k (a,b,c,d,e,f,g) =
      tick (k 'A') a + tick (k 'E') b + tick (k 'N') c +
      tick (k 'z') 'N' + tick (k '0') 'O' + tick (k 'K') 'T' +
      tick (k '0') d + tick (k 'M') e + tick (k '0') f + tick (k '[') g +
      tick (k 'N') 'M' + tick (k 'A') 'A' + tick (k 'M') 'N' := by
  have input : z13 = ['A','E','N','z','0','K','0','M','0','[','N','A','M'] := by decide +kernel
  simp only [charges,phrase,input,mismatches,List.zip_cons_cons,List.zip_nil_left,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,tick,Nat.add_zero,Nat.add_assoc]

theorem triangle (x a b : Char) : tick a b ≤ tick x a + tick x b := by
  unfold tick
  split <;> split <;> split <;> grind

theorem anchor {k : Key Char} (h : Matches k Anchors.outline) :
    k 'z' = 'N' ∧ k '0' = 'O' ∧ k 'K' = 'T' ∧ k 'N' = 'M' ∧ k 'A' = 'A' ∧ k 'M' = 'N' :=
  ⟨h ('z','N') (by decide +kernel),h ('0','O') (by decide +kernel),h ('K','T') (by decide +kernel),
    h ('N','M') (by decide +kernel),h ('A','A') (by decide +kernel),h ('M','N') (by decide +kernel)⟩

theorem odd (x d f : Char) (h : d ≠ f) :
    tick d 'O' + tick f 'O' ≤ tick x 'O' + tick x d + tick x f := by
  have one := triangle x d f
  have left := triangle x d 'O'
  have right := triangle x f 'O'
  by_cases same : x = 'O'
  · subst x
    simp [tick,eq_comm]
  have xx : tick x 'O' = 1 := ite_eq_right same
  have df : tick d f = 1 := ite_eq_right h
  have small (v : Char) : tick v 'O' ≤ 1 := by unfold tick; split <;> omega
  have d1 := small d
  have f1 := small f
  omega

theorem three (frozen : Bool) (x d f : Char) (fixed : frozen = true → x = 'O') :
    triple frozen d f ≤ tick x 'O' + tick x d + tick x f := by
  cases frozen
  · by_cases same : d = f
    · subst f
      simp only [triple,and_self,↓reduceIte]
      have le := triangle x d 'O'
      omega
    simpa [triple,same] using odd x d f same
  rw [fixed rfl]
  simp [triple,tick,eq_comm]

theorem lower {frozen : Bool} {k : Key Char} (hk : frozen = true → Matches k Anchors.outline)
    (v : Slots) : closest frozen v ≤ charges k v := by
  obtain ⟨a,b,c,d,e,f,g⟩ := v
  rw [folded,closest]
  have i := triangle (k 'A') a 'A'
  have j := triangle (k 'N') c 'M'
  have l := triangle (k 'M') e 'N'
  have z := three frozen (k '0') d f (fun yes => (anchor (hk yes)).2.1)
  omega

def picked (frozen : Bool) (d f : Char) := if frozen = false ∧ d = f then d else 'O'

def template (frozen : Bool) (b d f g : Char) : Key Char
  | 'A' => 'A'
  | 'E' => b
  | 'N' => 'M'
  | 'z' => 'N'
  | '0' => picked frozen d f
  | 'K' => 'T'
  | 'M' => 'N'
  | '[' => g
  | 'C' => 'R'
  | '9' => 'A'
  | 'J' => 'D'
  | '|' => 'I'
  | '#' => 'A'
  | 'O' => 'N'
  | 'k' => 'S'
  | '?' => 'I'
  | 'R' => 'C'
  | 'T' => 'H'
  | 'G' => 'E'
  | 'X' => 'S'
  | _ => 'A'

end Zodiac.Competition
