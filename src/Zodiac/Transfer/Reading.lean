import Zodiac.Transfer.Encoding

namespace Zodiac.Transfer

open Rotation Overlap
open Inverse (atPos)
open Forward (Near fill change clean edits)
open Local (menu joins text headText)
open Grammar (Expr)

set_option maxRecDepth 32768
set_option maxHeartbeats 120000000
set_option synthInstance.maxSize 4096

variable {w u v t x y z : Word} {a b c : Char} {k : Key Char} {i j n : Nat} {d : Bool}
variable {q r : Expr} {s : String} {p : Slot} {g : Record}

theorem weak (h : change b a = change b c) : either a c = true := by
  simp [either]
  unfold change at h
  split at h <;> split at h <;> grind

def linked (v : Word) (b : Char) (i j : Nat) :=
  change b (atPos v i) = change b (atPos v j)

theorem links (m : p ∈ slots) (h : agrees p (fill v b)) :
    linked v b 5 13 ∧ linked v b p.1 31 ∧ linked v b (p.1+1) p.2 := by
  obtain ⟨l,q,r,s⟩ := h
  obtain ⟨n,_,g⟩ := bounded _ m
  simp [fill] at l
  rw [Whole.letter _ (by omega),Whole.letter _ (by omega)] at q r s
  exact ⟨q,r,s⟩

theorem matchBlank (h : linked v b i j) (h' : atPos v i = ' ') :
    change b (atPos v j) = b := by
  rw [← h]
  simp [change,h']

theorem given (m : p ∈ slots) (h : agrees p (fill v b)) : change b (guess v p) = b := by
  obtain ⟨a,e,t⟩ := links m h
  unfold guess
  split
  · exact matchBlank a (eq_of_beq (by assumption))
  split
  · exact matchBlank (i:=13) (j:=5) (Eq.symm a) (eq_of_beq (by assumption))
  split
  · exact matchBlank e (eq_of_beq (by assumption))
  split
  · exact matchBlank (i:=31) (j:=p.1) (Eq.symm e) (eq_of_beq (by assumption))
  split
  · exact matchBlank t (eq_of_beq (by assumption))
  split
  · exact matchBlank (i:=p.2) (j:=p.1+1) (Eq.symm t) (eq_of_beq (by assumption))
  simp [change]

theorem twice (e : change b a = b) (v : Word) : fill v b = fill (fill v a) b := by
  simp only [fill,List.map_map]
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_apply]
  by_cases t : c = ' '
  · simpa [change,t] using e.symm
  simp [change,t]

theorem bounds (m : p ∈ slots) (h : agrees p (fill v b)) :
    enough v = true ∧ aligned v p = true := by
  obtain ⟨a,t,n⟩ := links m h
  have l := h.1
  simp [fill] at l
  have k := (bounded _ m).1
  have q := weak t
  have r : p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 2 := by omega
  refine ⟨?_,by simp [aligned,loose,q,weak n]⟩
  simp only [enough,l,loose,beq_self_eq_true,weak a,Bool.true_and,Bool.or_eq_true]
  grind

theorem leftBound (h : agrees p v) (m : p ∈ slots) : enough v = true ∧ aligned v p = true := by
  have z : fill v ' ' = v := by simp [fill,funext inert]
  apply bounds (b:=' ') m
  rwa [z]

theorem checkedLookup {f : Nat → Char} (h : enough (stamp f) = true) : lookup f = true := by
  simpa only [lookup,enough,loose,size,beq_self_eq_true,Bool.true_and,
    stamped (by decide : 0 < 32), stamped (by decide : 1 < 32), stamped (by decide : 2 < 32),
    stamped (by decide : 5 < 32),stamped (by decide : 13 < 32),stamped (by decide : 31 < 32)] using h

theorem classifyRecord (a : AllTested) (m : p ∈ slots) (n : g ∈ region p)
    (t : x ∈ Survivor.readings) (l : Whole.phrase w) (h : Near w (g.1.map k)) (j : joint x g.1 k) :
    g.1 = Survivor.tape ∧ g.1.map k = Survivor.literal ∧ w = Survivor.phrase := by
  have z := meet m (coordinates n) k
  obtain ⟨f,b,e,o⟩ := represented h z.1 (verified a l h m z)
  rw [e] at z
  obtain ⟨r,u⟩ := bounds m z
  rw [decideCase,checkedLookup r,Bool.not_true,Bool.false_or] at o
  have q := List.all_eq_true.mp o p m
  rw [certain,u,Bool.not_true,Bool.false_or] at q
  have result := List.all_eq_true.mp q _ n
  have h' := e.trans (twice (given m z) _)
  have c := (List.mem_filter.mp n).1
  simp only [accepted,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at result
  rcases result with (r|r)|⟨⟨r,s⟩,t⟩
  · exact (avoid t c j h' r).elim
  · exact (avoidFork t c j h' r).elim
  rw [s,Forward.literal (by unfold clean;decide +kernel : clean Survivor.literal)] at h'
  exact ⟨r,h',t⟩

end Zodiac.Transfer
