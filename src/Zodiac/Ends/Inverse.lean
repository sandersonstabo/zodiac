import Zodiac.Ends.Precursors

namespace Zodiac.Ends

open Rotation

theorem lengthAt (x : Word) (i j : Nat) : (exchangeAt x i j).length = x.length := by
  simp [exchangeAt]

theorem getAtMove {x : Word} {i j : Nat} (lt : i < j) (bound : j < x.length) :
    (exchangeAt x i j).getD i ' ' = x.getD j ' ' ∧
    (exchangeAt x i j).getD j ' ' = x.getD i ' ' := by
  have a : i < x.length := by omega
  constructor
  · rw [exchangeAt,List.getD_eq_getElem?_getD,List.getElem?_set_ne (by omega),
      List.getElem?_set_self a]
    rfl
  · rw [exchangeAt,List.getD_eq_getElem?_getD,List.getElem?_set_self (by simpa)]
    rfl

theorem outside (x : Word) (i j k : Nat) (a : i ≠ k) (b : j ≠ k) :
    (exchangeAt x i j).getD k ' ' = x.getD k ' ' := by
  simp [exchangeAt,List.getD_eq_getElem?_getD,a,b]

theorem involution {x : Word} {i j : Nat} (lt : i < j) (bound : j < x.length) :
    exchangeAt (exchangeAt x i j) i j = x := by
  have ⟨a,b⟩ := getAtMove lt bound
  unfold exchangeAt at a b ⊢
  rw [a,b]
  apply List.ext_getElem?
  intro k
  by_cases p : i = k
  · subst k
    have hi : i < x.length := by omega
    rw [List.getElem?_set_ne (by omega),List.getElem?_set_self (by simpa),
      List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    rfl
  by_cases q : j = k
  · subst k
    rw [List.getElem?_set_self (by simpa),List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound]
    rfl
  simp only [List.getElem?_set_ne p,List.getElem?_set_ne q]

theorem nearHook {y : Word} (e : exactInput y) {i j : Nat} (lt : i < j) (bound : j < 13)
    (h : consistent (exchangeAt y i j)) :
    (i = 10 ∧ j % 2 = 1) ∨ (j = 10 ∧ i % 2 = 1) := by
  obtain ⟨r,u⟩ := e
  have start := (fixedEdges u).2.2.2.1
  have len : y.length = 13 := u.1.length_eq
  have ev (k : Nat) (l : k < 13) (a : (exchangeAt y i j).getD k ' ' = '[') : k%2 = 1 :=
    h.2.1 k (List.mem_range.mpr (by rwa [lengthAt,len])) (by rw [a]; exact .head [])
  have ⟨a,b⟩ := getAtMove (x:=y) lt (by omega)
  by_cases pi : i = 10
  · left
    exact ⟨pi,ev _ bound (b.trans (by rw [pi,start]))⟩
  by_cases pj : j = 10
  · right
    exact ⟨pj,ev _ (Nat.lt_trans lt bound) (a.trans (by rw [pj,start]))⟩
  have bad := ev 10 (by omega) ((outside y i j 10 pi pj).trans start)
  omega

theorem restoreCenter {y : Word} (e : exactInput y) {i j : Nat} (lt : i < j) (bound : j < 13)
    (h : consistent (exchangeAt y i j)) : centered y := by
  have pos := nearHook e lt bound h
  have mid := h.1
  unfold centered at mid
  rw [outside _ _ _ 4 (by omega) (by omega),outside _ _ _ 6 (by omega) (by omega),
    outside _ _ _ 8 (by omega) (by omega)] at mid
  exact mid

end Zodiac.Ends
