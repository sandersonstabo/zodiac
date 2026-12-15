import Zodiac.Framed.Statements
import Zodiac.Separators.Frame

namespace Zodiac.Framed

open Rotation Clues Partial Separators

variable {f : Key Char} {w : Reading}

theorem reads (valid : Carries f w) : f 'E' = w.e ∧ f 'N' = w.n ∧ f 'z' = w.z ∧ f 'K' = w.k := by
  have text := valid.2.2.2.2
  rw [ten] at text
  simp [word] at text
  grind

theorem clash (ok : Cycling f) (c d : Char) (hc : c ∈ z13 ++ z32) (hd : d ∈ z13 ++ z32)
    (impossible : ¬Alphabet.NoDouble [c,d]) : f c ≠ f d := by
  intro eq
  have good := pair_ok (p := (c,f d)) (q := (d,f d)) ok hc hd eq rfl
  apply impossible
  simpa [allowed] using good

set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

theorem base (valid : Carries f w) : Base w := by
  have cycle := valid.1
  have start := valid.2.2.2.1
  obtain ⟨he,hn,hz,hk⟩ := reads valid
  have block : ∀ p ∈ "RADNS".toList, ∃ c ∈ z13 ++ z32,
      (c,p) ∈ frame ∧ ¬Alphabet.NoDouble ['N',c] := by decide +kernel
  refine ⟨?_,?_,?_⟩
  · intro seen
    obtain ⟨c,here,mark,conflict⟩ := block _ seen
    exact clash cycle 'N' c (by decide +kernel) here conflict (hn.trans (start _ mark).symm)
  · rw [← he,← hn]
    exact clash cycle _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · rw [← he,← hz,← hk,← (fixedLetters start).2.1]
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨clash cycle _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel),
           clash cycle _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel),
           clash cycle _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem suffix {i : Nat} (lo : 14 ≤ i) (hi : i ≤ 26) (valid : Carries f w)
    (near : mismatches f (tail i) ≤ 1) : Matches f (tail i).tail := by
  have bad := missingI f valid.1 valid.2.2.2.1 i lo hi
  rw [(rejects i (member lo hi)).2.2] at near
  simp only [mismatches,List.map_cons,List.sum_cons,ite_eq_right bad] at near
  have zero : mismatches f (tail i).tail = 0 := by unfold mismatches; omega
  have exactOnly (m : Mask) (h : mismatches f m = 0) : Matches f m := by
    induction m with
    | nil => simp [Matches]
    | cons p ps ih =>
      simp only [mismatches,List.map_cons,List.sum_cons,Nat.add_eq_zero_iff] at h
      simp only [Matches,List.forall_mem_cons]
      exact ⟨by simpa using h.1,ih h.2⟩
  exact exactOnly _ zero

end Zodiac.Framed
