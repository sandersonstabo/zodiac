import Zodiac.Only.Table
import Zodiac.Turns.Force

namespace Zodiac.Only

open Rotation Clues Partial Covering Turns

theorem keepingA {w : Schedule} {p : Spot} (h : possible w p) (ha : Matches w.key (form 'A')) :
    5 ≤ both skips w := by
  have sub : Anchors.span 'A' 'Y' ⊆ form 'A' := by decide +kernel
  have valid : Exact w 'A' 'Y' p :=
    ⟨h.1,h.2.1,fun q hq => ha q (sub hq),h.2.2.1⟩
  by_cases small : both skips w ≤ 4
  · have no := (necessary _ _ _ ⟨w,valid,small⟩).1
    simp at no
  omega

theorem charge (f : Schedule → Char → Word → Nat) (w : Schedule) :
    f w 'I' z13 + f w 'N' z13 + f w 'N' z32 + f w 'S' z32 ≤ both f w := by
  have order : alphabet = ['A','B','C','D','E','F','G','H','I','J','K','L','M',
    'N','O','P','Q','R','S','T','U','V','W','X','Y','Z'] := by decide +kernel
  simp only [both,order,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem needed {w : Schedule} {p : Spot} (h : possible w p)
    (hi : Matches w.key (form 'I')) (si : Turns.Nonempty p 'I') (sn : Turns.Nonempty p 'N') :
    (extra p 'I').length ≤ skips w 'I' z13 ∧
    (extra p 'N').length + 1 ≤ skips w 'N' z13 := by
  obtain ⟨a,e,n,z,o,t,m,y⟩ := keys hi
  have printed : z13 = ['A','E','N','z','0','K','0','M','0','[','N','A','M'] := by decide +kernel
  have left : project w.key 'I' z13 = ['A','A'] := by simp [project,printed,a,e,n,z,o,t,m,y]
  have right : project w.key 'N' z13 = ['z','M','M'] := by simp [project,printed,a,e,n,z,o,t,m,y]
  have i := enlarge h.1 h.2.2.1 si (by rw [left]; decide +kernel)
  have u := enlarge h.1 h.2.2.1 sn (by rw [right]; decide +kernel)
  rw [left] at i
  rw [right] at u
  change 1 + _ ≤ _ at i
  change 2 + _ ≤ _ at u
  have ab := back (wheel w 'I') 'A'
  have mb := back (wheel w 'N') 'M'
  rw [skips,skips,left,right]
  simp only [gaps,List.sum_cons,List.sum_nil]
  omega

theorem forced : Forced := by
  intro p w h cost
  have m := h.2.2.2
  have pair := nearest w.key
  have hi : Matches w.key (form 'I') := by
    rcases pair.2.mp (by omega) with a | i
    · have v := keepingA h a
      omega
    exact i
  obtain ⟨si,sn,info⟩ := check h hi
  obtain ⟨i,n⟩ := needed h hi si sn
  have posI := si.1
  have posN := sn.1
  have cap := charge skips w
  refine ⟨hi,?_⟩
  rcases info with far | ⟨on,two⟩ | ⟨place,os,c,member,pin,out⟩
  · omega
  · have hz := hi ('z','N') (by decide +kernel)
    have fail := repeatForces (a := 'N') h.1 'z' 'O' hz (by decide +kernel)
      (z32.take 14) ⟨z32.drop 14,(List.take_append_drop ..).symm⟩ (by decide +kernel)
      (by decide +kernel) (h.2.2.1 ('O','N') on)
    omega
  have fail := segmentForces (a := 'S') h.1 c 'O' (h.2.2.1 (c,'S') pin)
    (List.mem_of_mem_drop member) ((z32.drop 5).take 9)
    ⟨z32.take 5,z32.drop 14,by decide +kernel⟩ out (by decide +kernel) (h.2.2.1 ('O','S') os)
  have bi := positive w 'I' z13 (by omega)
  have bn := positive w 'N' z13 (by omega)
  have bs := positive w 'S' z32 fail
  have ca := charge breaks w
  exact ⟨place.1,place.2.1,place.2.2,by omega,by omega⟩

end Zodiac.Only
