import Zodiac.Statements

namespace Zodiac

theorem transcription :
    z13 = "AENz0K0M0[NAM".toList ∧
    z32 = "C9J|#Ok[AMf8?ORTGX6FDVj%HCELzPW9".toList := by
  decide +kernel

theorem sizes : z13.length = 13 ∧ z32.length = 32 ∧
    z13.eraseDups.length = 8 ∧ z32.eraseDups.length = 29 ∧
    (z13 ++ z32).eraseDups.length = 32 := by
  decide +kernel

def canonical {α : Type} (x : Short α) (y : Long α) (c : Char) : α :=
  (List.ofFn x ++ List.ofFn y).getD ((z13 ++ z32).idxOf c) (x 0)

theorem necessary {α : Type} (x : Short α) (y : Long α) (k : Key α) (h : Fits k x y) :
    ShortRules x ∧ LongRules y ∧ Links x y := by
  obtain ⟨u, v⟩ := h
  exact ⟨⟨(u 0).symm.trans (u 11), (u 2).symm.trans (u 10), (u 4).symm.trans (u 6),
            (u 4).symm.trans (u 8), (u 7).symm.trans (u 12)⟩,
         ⟨(v 0).symm.trans (v 25), (v 1).symm.trans (v 31), (v 5).symm.trans (v 13)⟩,
         ⟨(u 0).symm.trans (v 8), (u 1).symm.trans (v 26), (u 7).symm.trans (v 9),
            (u 9).symm.trans (v 7), (u 3).symm.trans (v 28)⟩⟩

set_option maxHeartbeats 5000000 in
theorem sufficient {α : Type} (x : Short α) (y : Long α) (h : ShortRules x ∧ LongRules y ∧ Links x y) :
    Fits (canonical x y) x y := by
  obtain ⟨⟨a,b,c,d,e⟩, ⟨f,g,i⟩, ⟨j,k,l,m,n⟩⟩ := h
  unfold Fits
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  repeat' first | apply And.intro | exact True.intro | rfl | assumption

theorem direct : DirectCriterion := by
  intro α x y
  exact ⟨fun ⟨k,h⟩ => necessary x y k h, fun h => ⟨canonical x y, sufficient x y h⟩⟩

end Zodiac
