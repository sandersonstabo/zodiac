import Zodiac.Only.Predictions
import Zodiac.Only.Force

namespace Zodiac.Only

open Rotation Clues Partial Covering Turns

def alphabetFor (p : Spot) (a : Char) :=
  ((z13 ++ z32).filter fun c => decide ((c,a) ∈ form 'I' ++ pins p)).eraseDups

def indexFor (p : Spot) (a : Char) :=
  (List.range 32).filterMap fun i => if z32.getD i ' ' ∈ alphabetFor p a then some (i+1) else none

def sizes (p : Spot) :=
  (alphabetFor p 'I').length = 2 ∧ (alphabetFor p 'N').length = 3 ∧
  (alphabetFor p 'M').length = 1 ∧ (alphabetFor p 'O').length = 1

def limited := ['I','N','M','O']

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem configs : ∀ r ∈ [15,16,17,18,19,20], sizes (r,9) ∧
    (∀ a ∈ limited, (alphabetFor (r,9) a).Nodup) ∧
    indexFor (r,9) 'O' = [] ∧ indexFor (r,9) 'M' = [] ∧
    indexFor (r,9) 'I' = [9,r+3] ∧ indexFor (r,9) 'N' = [10,r+5,29] := by
  unfold sizes
  decide +kernel

theorem choices {w : Schedule} {p : Spot} (h : holds w p) :
    p.1 ∈ [15,16,17,18,19,20] ∧ p = (p.1,9) := by
  obtain ⟨_,i,a,b,_⟩ := forced _ _ h.1 h.2
  exact ⟨by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega,Prod.ext rfl i⟩

theorem containment {w : Schedule} {p : Spot} (h : holds w p) (a : Char) :
    alphabetFor p a ⊆ wheel w a := by
  have key := (forced p w h.1 h.2).1
  intro c hc
  obtain ⟨mem,pair⟩ := List.mem_filter.mp (List.mem_eraseDups.mp hc)
  apply enter h.1.1 mem
  exact (List.mem_append.mp (of_decide_eq_true pair)).elim (key _) (h.1.2.2.1 _)

theorem budget (w : Schedule) :
    skips w 'I' z13 + skips w 'N' z13 + skips w 'S' z32 +
    skips w 'O' z13 + skips w 'M' z13 ≤ both skips w := by
  have order : alphabet = ['A','B','C','D','E','F','G','H','I','J','K','L','M',
    'N','O','P','Q','R','S','T','U','V','W','X','Y','Z'] := by decide +kernel
  simp only [both,order,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem caps {w : Schedule} {p : Spot} (h : holds w p) :
    (wheel w 'I').length ≤ 2 ∧ (wheel w 'N').length ≤ 3 ∧ (wheel w 'M').length ≤ 1 ∧
    (wheel w 'O').length ≤ 1 ∧ skips w 'I' z13 = 1 ∧ skips w 'N' z13 = 2 ∧ skips w 'S' z32 = 1 := by
  have low := h.2
  have bound := budget w
  have alt := (forced p w h.1 low).1
  have inRange := choices h
  have on : ('O','S') ∈ pins p ∧ afterS p := by
    rw [inRange.2]
    exact (by unfold afterS; decide +kernel :
      ∀ r ∈ [15,16,17,18,19,20], ('O','S') ∈ pins (r,9) ∧ afterS (r,9)) _ inRange.1
  obtain ⟨si,sn,_⟩ := check h.1 alt
  obtain ⟨i,n⟩ := needed h.1 alt si sn
  have posI := si.1
  have posN := sn.1
  obtain ⟨os,c,member,pin,out⟩ := on
  have fail := segmentForces (a := 'S') h.1.1 c 'O' (h.1.2.2.1 (c,'S') pin)
    (List.mem_of_mem_drop member) ((z32.drop 5).take 9)
    ⟨z32.take 5,z32.drop 14,by decide +kernel⟩ out (by decide +kernel) (h.1.2.2.1 ('O','S') os)
  have tight : skips w 'I' z13 = 1 ∧ skips w 'N' z13 = 2 ∧ skips w 'S' z32 = 1 ∧
      skips w 'O' z13 = 0 ∧ skips w 'M' z13 = 0 := by omega
  refine ⟨?_,?_,?_,?_,tight.1,tight.2.1,tight.2.2.1⟩
  all_goals
    obtain ⟨aa,ee,nn,zz,oo,tt,mm,yy⟩ := keys alt
    have printed : z13 = ['A','E','N','z','0','K','0','M','0','[','N','A','M'] := by decide +kernel
    simp [skips,project,printed,aa,ee,nn,zz,oo,tt,mm,yy,gaps] at tight
  · have v := back (wheel w 'I') 'A'
    omega
  · have v := back (wheel w 'N') 'M'
    omega
  · have v := back (wheel w 'M') 'N'
    omega
  have v := back (wheel w 'O') '0'
  omega

end Zodiac.Only
