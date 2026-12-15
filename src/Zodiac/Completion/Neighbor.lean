import Zodiac.Completion.Statements
import Zodiac.Slots.Period
import Zodiac.Freedom.Reassign

namespace Zodiac.Completion

open Rotation

variable {w : Word} {a : Char}

theorem emptyStart (ok : Follows w) : Common [] w := by
  obtain ⟨c,nd,h⟩ := ok
  exact ⟨c,nd,⟨0,List.nil_infix⟩,h⟩

theorem oneStart (ok : Follows w) (seen : a ∈ w) : Common [a] w := by
  obtain ⟨c,nd,h⟩ := ok
  obtain ⟨front,back,eq⟩ := List.mem_iff_append.mp (mem_fragment h seen)
  refine ⟨c,nd,⟨1,front,back,?_⟩,h⟩
  simp [copies,eq]

theorem chooseNext {c : Word} (present : a ∈ c) : ∃ b ∈ c, Fragment c [a,b] := by
  obtain ⟨left,right,rfl⟩ := List.mem_iff_append.mp present
  cases right with
  | cons b rest =>
    refine ⟨b,by simp,1,left,rest,?_⟩
    simp [copies,List.append_assoc]
  | nil =>
    cases left with
    | nil => exact ⟨a,by simp,2,[],[],rfl⟩
    | cons b rest =>
      refine ⟨b,by simp,2,b::rest,rest ++ [a],?_⟩
      simp [copies,List.replicate_succ,List.append_assoc]

theorem twoStart (ok : Follows w) (seen : a ∈ w) : ∃ b ∈ w, Common [a,b] w := by
  obtain ⟨c,nd,sub,_,_,right⟩ := (Slots.bounded _ _).mp (emptyStart ok)
  obtain ⟨b,hb,frag⟩ := chooseNext (mem_fragment right seen)
  exact ⟨b,by simpa using sub hb,c,nd,frag,right⟩

theorem startOrShort (ok : Follows w) (seen : a ∈ w ∨ w.Nodup) : Common [a] w :=
  seen.elim (oneStart ok) (Freedom.shortCommon (by simp))

end Zodiac.Completion
