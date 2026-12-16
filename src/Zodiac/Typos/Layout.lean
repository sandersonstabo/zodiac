import Zodiac.Typos.Readings
import Zodiac.Turns.Force
import Zodiac.Covering.Links

namespace Zodiac.Typos

open Clues Turns Precedence

theorem parts {k : Key Char} {r : Nat} {s t : Letters} (h : spelled k r (s ++ t)) :
    spelled k r s ∧ ((z32.map k).drop (r+s.length)).take t.length = t := by
  obtain ⟨size,h⟩ := h
  rw [List.length_append] at size
  constructor
  · refine ⟨by omega,?_⟩
    intro j c eq
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp eq
    exact h _ _ ((List.getElem?_append_left lt).trans eq)
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_take,List.getElem?_drop]
  split
  next lt =>
    have real : (s ++ t)[s.length+j]? = some t[j] := by
      rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_eq_getElem lt]
    rw [Nat.add_assoc,h _ _ real,List.getElem?_eq_getElem lt]
  next ge => exact (List.getElem?_eq_none (by omega)).symm

theorem exactBlocks {w : Schedule} {a b : List String} {r i : Nat}
    (c : CoversAll w) (n : near w.key) (h : complete w.key a b r i) :
    Exact w 'I' 'Y' (r+(numeral a).length+1,i+(numeral b).length+1) := by
  have ok := must n h
  obtain ⟨_,_,p,q,sep⟩ := h
  have lr := p.1
  have li := q.1
  simp only [Precedence.apart,phrase,List.length_append,show "RADIANS".toList.length = 7 from rfl,
    show "INCHES".toList.length = 6 from rfl] at lr li sep
  refine ⟨c,(Covering.shape _).mpr ?_,ok,?_⟩
  · simp only [show z32.length = 32 from rfl]
    omega
  have x := placed _ _ _ (parts p).2
  have y := placed _ _ _ (parts q).2
  simp only [Covering.pins,Nat.add_sub_cancel]
  exact fun j hj => (List.mem_append.mp hj).elim (x j) (y j)

theorem avoidA {k : Key Char} {b : List String} {i : Nat}
    (v : valid b) (p : spelled k i (numeral b)) (ak : k 'A' = 'A')
    (lo : 8 < i+(numeral b).length) : 8 < i := by
  apply Nat.lt_of_not_ge
  intro le
  have cell := read p (pos:=8) ⟨le,lo⟩ (c:='A') (by rw [← ak];rfl)
  obtain ⟨x,hx,hit⟩ := List.mem_flatMap.mp (List.mem_iff_getElem?.mpr ⟨_,cell⟩)
  exact (words _ (v.2 x hx)).2.2.1 hit

theorem layout {w : Schedule} {a b : List String} {r i : Nat}
    (c : CoversAll w) (n : near w.key) (h : complete w.key a b r i) (l : both skips w ≤ 4) :
    r = 20 ∧ (numeral a).length = 3 ∧ i+(numeral b).length = 14 ∧
    (numeral b).length ≤ 5 ∧ Exact w 'I' 'Y' (24,15) := by
  have p := exactBlocks c n h
  have ak := (Turns.known p).1
  rcases restricted ⟨w,p,l⟩ with early|late
  · have y : 'Y' = 'I' := early.2.1
    exact ((by decide +kernel : 'Y' ≠ 'I') y).elim
  obtain ⟨x,_,_,_,y⟩ := late
  simp only [List.mem_cons,List.not_mem_nil,or_false] at y
  obtain ⟨va,vb,f,g,sep⟩ := h
  have al := lengths va
  have bl := lengths vb
  have pos := avoidA vb (parts g).1 ak (by omega)
  simp only [Precedence.apart,phrase,List.length_append,show "RADIANS".toList.length = 7 from rfl,
    show "INCHES".toList.length = 6 from rfl] at sep
  have fr : r + (numeral a).length + 1 = 24 := x
  have fi : i + (numeral b).length + 1 = 15 := by omega
  rw [fr,fi] at p
  exact ⟨by omega,by omega,by omega,by omega,p⟩

end Zodiac.Typos
