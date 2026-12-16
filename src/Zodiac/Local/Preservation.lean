import Zodiac.Local.Screen

namespace Zodiac.Local

open Rotation Window Inverse
open Grammar (Expr Shape choices term fitting connects present)

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad d : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {p q : Expr} {m : Shape} {s : String}

theorem seen (h : Terms.position y w i) (n : y.length = 32) :
    probe w i j = ' ' ∨ probe w i j = atPos y j := by
  unfold probe
  split
  · by_cases hj : j-i < w.length
    · right
      have f := Terms.relative h n hj
      rw [show i + (j-i) = j by omega] at f
      exact f.symm
    · left
      rw [atPos,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
      rfl
  · exact Or.inl rfl

theorem possible (h : Terms.position y w i) (n : y.length = 32) (g : atPos y j ∈ domain) :
    allowed (probe w i j) = true := by
  rcases seen (j:=j) h n with r|r
  · simp [allowed,r]
  · simp [allowed,r,g]

theorem pass (h : Terms.position y w i) (f : legal y) : screen w i = true := by
  obtain ⟨n,l,c,t,e,_⟩ := f
  simp only [screen,possible h n l,possible h n c,possible h n t,Bool.true_and]
  rcases seen (j:=13) h n with r|r
  · simp [r]
  rcases seen (j:=5) h n with r'|r'
  · simp [r']
  simp [r,r',e]

theorem recurring (h : Terms.position y w i) (f : legal y) : through w i = true := by
  obtain ⟨n,_,_,_,_,t,_⟩ := f
  simp only [through,Bool.or_eq_true,Bool.not_eq_true']
  by_cases a : probe w i 13 ∈ ['L','S']
  · right
    have r : probe w i 13 = atPos y 13 := (seen h n).resolve_left (by intro m; simp [m] at a)
    rw [r] at a
    obtain ⟨v,lv,e⟩ := List.mem_iff_getElem.mp (t a)
    have lv' := lv
    rw [List.length_take,List.length_drop] at lv'
    rw [List.getElem_take,List.getElem_drop,← atIndex] at e
    refine List.any_eq_true.mpr ⟨v,List.mem_range.mpr (by omega),?_⟩
    rcases seen (j:=6+v) h n with p|p
    · simp [p]
    simp [p,e,r]
  left
  simpa using a

theorem cap (h : Terms.position y w i) (f : legal y) : w.count 'A' ≤ 4 := by
  have g : w.Sublist y := h.2 ▸ (List.take_sublist w.length (y.drop i)).trans (List.drop_sublist i y)
  exact Nat.le_trans (g.count_le 'A') f.2.2.2.2.2.2

theorem together (h : Terms.position y u i) (g : Terms.position y v (i + u.length)) :
    Terms.position y (u ++ v) i := by
  have r := g.1
  rw [Terms.position,List.length_append,List.take_add,h.2,List.drop_drop,g.2]
  exact ⟨by omega,rfl⟩

theorem part (h : Terms.position y (u ++ v) i) : Terms.position y u i := by
  have g : Terms.position y ([] ++ u ++ v) i := h
  exact Grammar.core g

end Zodiac.Local
