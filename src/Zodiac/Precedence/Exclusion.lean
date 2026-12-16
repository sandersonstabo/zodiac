import Zodiac.Precedence.Grammar
import Zodiac.Only.Closest

namespace Zodiac.Precedence

theorem geometry : Geometry := by
  unfold Geometry apart hits covers
  omega

theorem lengths {l : List String} (h : valid l) : 3 ≤ (numeral l).length := by
  cases l with
  | nil => exact False.elim (h.1 rfl)
  | cons w t =>
    have ge := (words w (h.2 _ (by simp))).1
    simp only [numeral,List.flatMap_cons,List.length_append]
    omega

theorem read {k : Key Char} {start pos : Nat} {s : Letters} {c : Char}
    (h : spelled k start s) (here : covers start s.length pos)
    (letter : (z32.map k)[pos]? = some c) : s[pos-start]? = some c := by
  unfold covers at here
  have small : pos-start < s.length := by omega
  have real := h.2 _ _ (List.getElem?_eq_getElem small)
  rw [show start+(pos-start)=pos by omega] at real
  exact (List.getElem?_eq_getElem small).trans (real.symm.trans letter)

theorem avoid27 {k : Key Char} {start : Nat} {s : Letters} (gram : guarded s)
    (h : spelled k start s) (e : k 'E' = 'A') (z : k 'z' = 'N') :
    ¬covers start s.length 26 := by
  intro here
  obtain ⟨lt,avoid⟩ := gram.1 _ (read h here (c:='A') (by rw [← e]; rfl))
  unfold covers at here
  apply avoid
  rw [show 26-start+2 = 28-start by omega]
  exact read (pos:=28) h (by unfold covers; omega) (by rw [← z]; rfl)

theorem avoid8 {k : Key Char} {start : Nat} {s : Letters} (gram : guarded s)
    (h : spelled k start s) (long : 9 ≤ s.length) (y : k '[' = 'Y') (a : k 'A' ∈ ['I','A']) :
    ¬covers start s.length 7 := by
  intro here
  have pos := read h here (c:='Y') (by rw [← y]; rfl)
  have hs := here.1
  have inside : covers start s.length 8 := by unfold covers; omega
  have letter := read h inside (c:=k 'A') rfl
  have trouble : troublesome s[7-start+1]? := by
    rw [show 7-start+1 = 8-start by omega,letter]
    simpa [troublesome] using a
  obtain ⟨room,avoid,last⟩ := gram.2 _ pos trouble
  have forced := h.2 _ _ last
  rw [show start+(7-start+6) = 13 by omega] at forced
  change some (k 'O') = some 'S' at forced
  have ko := Option.some.inj forced
  have prev := read h (pos:=5) (by unfold covers; omega) (c:='S') (by rw [← ko]; rfl)
  apply avoid
  rw [show 7-start-2 = 5-start by omega]
  exact prev

theorem exclusion : Exclusion := by
  rintro k a b r i ⟨ha,hb,p,q,sep⟩
  have x : 10 ≤ (phrase a "RADIANS").length := by
    have la := lengths ha
    rw [phrase,List.length_append,show "RADIANS".toList.length=7 from rfl]
    omega
  have y : 9 ≤ (phrase b "INCHES").length := by
    have lb := lengths hb
    rw [phrase,List.length_append,show "INCHES".toList.length=6 from rfl]
    omega
  have g := grammar (u:="RADIANS") (by simp) ha.2
  have f := grammar (u:="INCHES") (by simp) hb.2
  by_cases hook : k '[' = 'Y'
  · by_cases mid : k 'A' ∈ ['I','A']
    · by_cases e : k 'E' = 'A'
      · refine Or.inr (Or.inr (Or.inr fun z => ?_))
        rcases (geometry r i _ _ x y p.1 q.1 sep).1 with (h|h)|(h|h)
        · exact avoid8 g p (by omega) hook mid h
        · exact avoid8 f q y hook mid h
        · exact avoid27 g p e z h
        · exact avoid27 f q e z h
      exact .inr (.inr (.inl e))
    exact .inr (.inl mid)
  exact .inl hook

theorem lower {k : Key Char} {a b : List String} {r i : Nat} (h : complete k a b r i) :
    3 ≤ mismatches k Only.target := by
  obtain ⟨base,eq⟩ := Only.nearest k
  by_cases low : mismatches k Only.target = 2
  · have no := exclusion _ _ _ _ _ h
    rcases eq.mp low with first|first <;>
      simp only [Clues.Matches,Only.form,List.forall_mem_cons] at first <;>
      simp [first] at no
  omega

end Zodiac.Precedence
