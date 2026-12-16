import Zodiac.Anchors.Second
import Zodiac.Anchors.Family
import Zodiac.Spelling.Window

namespace Zodiac.Anchors

open Rotation Clues Interior Partial

def double : Mask := [('A','A'),('M','N')]

def laterKey (m : Mask) : Mask :=
  let assign (s v : Char) := if s ∈ signs (inner m) then [] else [(s,v)]
  inner m ++ [('0','O'),('N','M'),('K','T')] ++ assign 'E' 'B' ++ assign 'z' 'F'

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem cuts : ∀ m ∈ options, check 3 double m = true ∨
    m ∈ allLater ∧ 2 ≤ rejected double m ∧ rest double m = inner m ∧ ('[','I') ∈ inner m := by
  decide +kernel

theorem witnesses : ∀ m ∈ allLater, certificate ⟨laterKey m,m⟩ 1 2 outline ∧
    ('A','A') ∈ laterKey m ∧ ('M','N') ∈ laterKey m := by decide +kernel

theorem windows : WindowSet := by
  refine ⟨?_,?_,by decide +kernel⟩
  · intro k hk a b m hm lim
    have known : Matches k double := by simp [Matches,double,a,b]
    have inPair : Inside double := by decide +kernel
    rcases cuts m hm with bad | ⟨mem,two,eq,h⟩
    · have := sound hk known inPair m hm bad
      omega
    have out := discarded hk known inPair m fun q hq =>
      List.mem_append_right _ (Interior.inside _ hm q hq)
    rw [eq] at out
    have pass : Matches k (inner m) := Spelling.Example.none (by omega)
    exact ⟨mem,pass,pass _ h⟩
  intro m hm
  obtain ⟨⟨ok,mem,small,large⟩,ha,hb⟩ := witnesses _ hm
  obtain ⟨k,cyc,known,_⟩ := realize ok
  exact ⟨mem,k,cyc,known _ ha,known _ hb,
    Nat.le_trans (cost known _) small,Nat.le_trans (cost known _) large⟩

end Zodiac.Anchors
