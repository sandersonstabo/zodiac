import Zodiac.Typos.Limits
import Zodiac.Typos.Witness

namespace Zodiac.Typos

open Turns Precedence Clues Numbers

theorem single {l : List String} (h : valid l) (len : (numeral l).length ≤ 5) :
    ∃ w ∈ names, numeral l = w.toList := by
  cases l with
  | nil => exact False.elim (h.1 rfl)
  | cons w t =>
    have ok := h.2 w (by simp)
    by_cases empty : t = []
    · exact ⟨w,ok,by simp [numeral,empty]⟩
    have x := (words _ ok).1
    have y := lengths (l:=t) ⟨empty,fun j mem => h.2 j (by simp [mem])⟩
    change 3 ≤ (t.flatMap String.toList).length at y
    simp only [numeral,List.flatMap_cons,List.length_append] at len
    omega

def admissible (m : Mask) : Bool :=
  m.all fun q => decide ((q.1 ∈ "DVjf8?O".toList → q.2 ≠ 'N' ∧ q.2 ≠ 'O') ∧
    (q.1 = 'M' → q.2 = 'N') ∧ (q.1 = 'O' → q.2 ≠ 'E'))

theorem condition {k : Key Char} {s : Letters} {i : Nat} (t : Tight k) (v : spelled k i s) :
    admissible ((z32.drop i).zip s) := by
  have ok := placed k s i (by
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_take,List.getElem?_drop]
    split
    next lt => exact (v.2 _ _ (List.getElem?_eq_getElem lt)).trans (List.getElem?_eq_getElem lt).symm
    next ge => exact (List.getElem?_eq_none (by omega)).symm)
  apply List.all_eq_true.mpr
  rintro ⟨c,d⟩ p
  have eq : k c = d := ok _ p
  subst d
  simp only [decide_eq_true_eq]
  exact ⟨fun hc => (t.1 c hc).symm,fun e => e ▸ t.2.1,fun e => e ▸ t.2.2.1⟩

theorem choices : ∀ s ∈ names,
    (s.toList.length = 3 → admissible ((z32.drop 20).zip s.toList) → s = "SIX") ∧
    (s.toList.length ≤ 5 → admissible ((z32.drop (14-s.toList.length)).zip s.toList) → s = "SIX") :=
  by decide +kernel

theorem mustBeEarly {w : Schedule} {x y : Char} {a b : List String} {r i : Nat}
    (c : CoversAll w) (m : Matches w.key (Anchors.span x y))
    (h : complete w.key a b r i) (l : both skips w ≤ 4) :
    earlier x y (r+(numeral a).length+1,i+(numeral b).length+1) := by
  have units := exactUnits c m h
  rcases restricted ⟨w,units,l⟩ with early|late
  · exact early
  have xi := late.2.1
  subst x
  obtain ⟨rfl,al,finish,bl,ok⟩ := layout h units late
  have t := tight ok l late.2.2.1 late.2.2.2.1
  obtain ⟨va,vb,p,q,_⟩ := h
  have first := (parts p).1
  have next := (parts q).1
  obtain ⟨u,hu,x⟩ := single va (by omega)
  obtain ⟨v,hv,y⟩ := single vb bl
  rw [x] at first al
  rw [y] at next finish bl
  have iEq : i = 14-v.toList.length := by omega
  rw [iEq] at next
  have eu := (choices _ hu).1 al (condition t first)
  have ev := (choices _ hv).2 bl (condition t next)
  subst u v
  have a : some (w.key 'j') = some 'X' := first.2 2 'X' rfl
  have b : some (w.key 'O') = some 'X' := next.2 2 'X' rfl
  exact (t.2.2.2 (Option.some.inj a) (Option.some.inj b)).elim

theorem minimum {w : Schedule} {a b : List String} {r i : Nat}
    (c : CoversAll w) (n : near w.key) (h : complete w.key a b r i) : 5 ≤ both skips w := by
  have m := must n h
  unfold flipped at m
  by_cases l : both skips w ≤ 4
  · exact ((by decide +kernel : 'Y' ≠ 'I') (mustBeEarly c m h l).2.1).elim
  omega

theorem price : Price :=
  ⟨fun _ _ _ _ _ => minimum,sample,_,_,_,_,costs.1,shortSample,longSample,costs.2⟩

end Zodiac.Typos
