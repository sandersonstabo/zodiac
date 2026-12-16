import Zodiac.Anchors.Window

namespace Zodiac.Anchors

open Rotation Clues Interior Partial

def changed : Mark := ('M','N')

def fixed : Mask := pins.erase changed ++ first.erase lost

def extended (x : Char) : Mask :=
  "AENz0KM[f?OC9J|#".toList.zip (['A',x] ++ "MNOTDRINSINCHE".toList)

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem all : ∀ x ∈ completions, certificate ⟨extended x,first⟩ 1 1 pins ∧
    x ∈ alphabet ∧ ('E',x) ∈ extended x := by decide +kernel

theorem exclusions : ∀ x ∈ alphabet, x ∈ completions ∨ ∃ p ∈ fixed, ¬ allowed p ('E',x) := by
  decide +kernel

theorem force {k : Key Char} {m : Mask} (tight : Tight k m) :
    m = first ∧ Matches k fixed := by
  obtain ⟨hk,hm,h,g⟩ := tight
  have no : k 'M' ≠ 'N' := by
    intro b
    have := (barriers k hk m hm).2.1 b
    omega
  have p := only (p := changed) pins (by decide +kernel) no h
  have s : k 'A' = 'A' := p ('A','A') (by decide +kernel)
  have t : k 'z' = 'N' := p ('z','N') (by decide +kernel)
  obtain ⟨rfl,q,_⟩ := pairForcesWindow k hk s t m hm g
  exact ⟨rfl,fun i hi => (List.mem_append.mp hi).elim (p i) (q i)⟩

theorem plain {k : Key Char} (known : Matches k fixed) : z13.map k = family (k 'E') := by
  have a : k 'A' = 'A' := known ('A','A') (by decide +kernel)
  have n : k 'N' = 'M' := known ('N','M') (by decide +kernel)
  have z : k 'z' = 'N' := known ('z','N') (by decide +kernel)
  have o : k '0' = 'O' := known ('0','O') (by decide +kernel)
  have t : k 'K' = 'T' := known ('K','T') (by decide +kernel)
  have d : k 'M' = 'D' := known ('M','D') (by decide +kernel)
  have r : k '[' = 'R' := known ('[','R') (by decide +kernel)
  have printed : z13 = ['A','E','N','z','0','K','0','M','0','[','N','A','M'] := by decide +kernel
  rw [printed]
  simp only [List.map_cons,List.map_nil,a,n,z,o,t,d,r]
  rfl

theorem choices : Choices := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s m
  constructor
  · rintro ⟨k,hk,hx,rfl⟩
    obtain ⟨eq,known⟩ := force hk
    refine ⟨eq,k 'E',?_,plain known⟩
    rcases exclusions _ hx with yes | ⟨p,hp,no⟩
    · exact yes
    have seen : Inside fixed := by decide +kernel
    exact (no (pair_ok hk.1 (seen p hp)
      (show 'E' ∈ z13 ++ z32 by decide +kernel) (known _ hp) rfl)).elim
  rintro ⟨rfl,x,hx,rfl⟩
  obtain ⟨⟨ok,mem,small,large⟩,letter,atE⟩ := all _ hx
  obtain ⟨k,cyc,known,_⟩ := realize ok
  have tight : Tight k first :=
    ⟨cyc,mem,Nat.le_trans (cost known _) small,Nat.le_trans (cost known _) large⟩
  have e : k 'E' = x := known _ atE
  exact ⟨k,tight,by rwa [e],by rw [plain (force tight).2,e]⟩

end Zodiac.Anchors
