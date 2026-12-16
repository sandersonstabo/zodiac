import Zodiac.Only.Tight
import Zodiac.Free.Admit

namespace Zodiac.Free

open Rotation Clues Partial Covering Turns Only

theorem base {w : Schedule} {r : Nat} (h : holds w (r,9)) :
    r ∈ starts ∧ Matches w.key (marks r) := by
  have key := (forced _ _ h.1 h.2).1
  exact ⟨(choices h).1,fun q hq => (List.mem_append.mp hq).elim (key q) (h.1.2.2.1 q)⟩

theorem scopeS {w : Schedule} {r : Nat} (h : holds w (r,9)) :
    (wheel w 'S').length ≤ if w.key 'k' = 'S' then 3 else 2 := by
  let part := (z32.drop 5).take 9
  have one : skips w 'S' z32 = 1 := (tight w (r,9) h).2.2.2.2.2.2.1
  have cap : (gaps (wheel w 'S') (project w.key 'S' part)).sum ≤ 1 := by
    have eq : z32 = z32.take 5 ++ part ++ z32.drop 14 := by decide +kernel
    have t : skips w 'S' (z32.take 5 ++ part ++ z32.drop 14) = 1 := (congrArg (skips w 'S') eq).symm.trans one
    have left := suffix (wheel w 'S') (project w.key 'S' (z32.take 5)) (project w.key 'S' part)
    have right := monotone (wheel w 'S') (project w.key 'S' (z32.take 5) ++ project w.key 'S' part)
      (project w.key 'S' (z32.drop 14))
    simp only [skips,project,List.filter_append] at t left right ⊢
    omega
  have key := (forced _ _ h.1 h.2).1
  have unit (q : Char × Char) (mem : q ∈ (z32.drop 8).zip "INCHES".toList) : w.key q.1 = q.2 :=
    h.1.2.2.1 q (List.mem_append_right _ mem)
  have o : w.key 'O' = 'S' := unit ('O','S') (by decide +kernel)
  have f : w.key 'f' = 'C' := unit ('f','C') (by decide +kernel)
  have u : w.key '8' = 'H' := unit ('8','H') (by decide +kernel)
  have q : w.key '?' = 'E' := unit ('?','E') (by decide +kernel)
  have seg : part = ['O','k','[','A','M','f','8','?','O'] := by decide +kernel
  obtain ⟨i,_,_,_,_,_,n,y⟩ := keys key
  by_cases b : w.key 'k' = 'S'
  · have t := twice (wheel w 'S') 'O' 'k'
    simp [project,seg,o,f,u,q,i,n,y,b,gaps] at cap
    rw [ite_eq_left b]
    omega
  have t := Turns.back (wheel w 'S') 'O'
  simp [project,seg,o,f,u,q,i,n,y,b,gaps] at cap
  rw [ite_eq_right b]
  omega

def signs (r : Nat) (b : Bool) := (stock.filter (mask r b 'S')).eraseDups

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem sizeS : ∀ r ∈ starts, ∀ b ∈ [true,false],
    (signs r b).Nodup ∧ (signs r b).length = if b then 3 else 2 := by decide +kernel

theorem measured {w : Schedule} {r : Nat} (h : holds w (r,9)) :
    (wheel w 'S').length = (if w.key 'k' = 'S' then 3 else 2) ∧
    wheel w 'S' ⊆ signs r (w.key 'k' == 'S') := by
  let b := w.key 'k' == 'S'
  obtain ⟨nd,len⟩ := sizeS r (base h).1 b (by cases b <;> simp)
  have below : signs r b ⊆ wheel w 'S' := by
    intro c hc
    obtain ⟨mem,pin⟩ := List.mem_filter.mp (List.mem_eraseDups.mp hc)
    apply enter h.1.1 mem
    rcases of_decide_eq_true pin with e | ⟨_,rfl,cond⟩
    · exact (base h).2 (c,'S') e
    exact beq_iff_eq.mp cond
  have small := nd.length_le_of_subset below
  have upper := scopeS h
  simp only [b,beq_iff_eq] at len small
  refine ⟨by omega,?_⟩
  intro c hc
  by_cases inside : c ∈ signs r b
  · exact inside
  have new := (List.nodup_cons.mpr ⟨inside,nd⟩).length_le_of_subset
    (show c :: signs r b ⊆ wheel w 'S' from by
      intro a ha
      rcases List.mem_cons.mp ha with rfl|old
      · exact hc
      exact below old)
  simp only [List.length_cons,b] at new
  omega

end Zodiac.Free
