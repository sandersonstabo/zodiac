import Zodiac.Prefix.Statements
import Zodiac.Typos.Minimum
import Zodiac.Turns.Three

namespace Zodiac.Prefix

open Turns Clues Precedence

def point (a b : List String) (r i : Nat) := (r+(numeral a).length+1,i+(numeral b).length+1)

theorem anchoredSpan {k : Key Char} (ok : Matches k Anchors.pins) :
    Matches k (Anchors.span (k 'E') (k '[')) := by
  have sub : Anchors.outline ⊆ Anchors.pins := by decide +kernel
  intro q hq
  rcases List.mem_append.mp hq with earlier|later
  · exact ok q (sub earlier)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at later
  rcases later with rfl|rfl <;> rfl

theorem early {w : Schedule} {a b : List String} {r i : Nat}
    (h : anchored w a b r i) (l : both skips w ≤ 4) :
    Exact w (w.key 'E') 'I' (point a b r i) ∧ w.key '[' = 'I' ∧ w.key 'E' ≠ 'O' ∧
    r+(numeral a).length = 4 ∧ 14 ≤ i ∧ 18 ≤ i+(numeral b).length+1 ∧ i+(numeral b).length+1 ≤ 23 := by
  obtain ⟨cover,hh,blocks⟩ := h
  have exact := Typos.exactUnits cover (anchoredSpan hh) blocks
  have ready := Typos.mustBeEarly cover (anchoredSpan hh) blocks l
  obtain ⟨start,hook,off,places⟩ := ready
  rw [hook] at exact
  have left : r+(numeral a).length+1 = 5 := start
  have value : w.key 'O' = 'A' := exact.2.2.2 ('O','A') (by
    simp only [Covering.pins,left]
    exact List.mem_append_left _ (by decide +kernel))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at places
  have ends : 14 ≤ i+(numeral b).length := by omega
  have after : 14 ≤ i := by
    by_cases small : i ≤ 13
    · have cell := read (Typos.parts blocks.2.2.2.1).1 (pos:=13)
        ⟨small,ends⟩ (c:='A') (by rw [← value];rfl)
      obtain ⟨u,hu,hit⟩ := List.mem_flatMap.mp (List.mem_iff_getElem?.mpr ⟨_,cell⟩)
      exact ((words _ (blocks.2.1.2 u hu)).2.2.1 hit).elim
    omega
  have bl := lengths blocks.2.1
  exact ⟨exact,hook,off,by omega,after,by omega,by omega⟩

theorem one {l : List String} (v : valid l) (lim : (numeral l).length ≤ 4) :
    ∃ u ∈ Numbers.names, l = [u] := by
  cases l with
  | nil => exact False.elim (v.1 rfl)
  | cons u t =>
    have ok := v.2 u (by simp)
    by_cases empty : t = []
    · exact ⟨u,ok,by rw [empty]⟩
    have x := (words _ ok).1
    have y := lengths (l:=t) ⟨empty,fun j mem => v.2 j (by simp [mem])⟩
    change 3 ≤ (t.flatMap String.toList).length at y
    simp only [numeral,List.flatMap_cons,List.length_append] at lim
    omega

end Zodiac.Prefix
