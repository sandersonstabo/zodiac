import Zodiac.Typos.Cells
import Zodiac.Precedence.Minimum

namespace Zodiac.Typos

open Clues Edit Precedence

theorem mask : Anchors.span 'I' 'Y' =
    [('A','A'),('N','M'),('z','N'),('0','O'),('K','T'),('0','O'),('M','N'),
     ('0','O'),('N','M'),('A','A'),('M','N'),('E','I'),('[','Y')] := by decide +kernel

theorem readings : Readings := by
  intro k
  have printed : z13 = ['A','E','N','z','0','K','0','M','0','[','N','A','M'] := by decide +kernel
  have start : source = ['I','A','M','N','O','T','O','N','L','Y','M','A','N'] := by decide +kernel
  simp [flipped,mask,Matches,Only.form]
  constructor
  · rintro ⟨e,f,h⟩
    have p := necessaryPaths k e f h
    obtain ⟨_,a,b,_,ok⟩ := h
    simp only [paths,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at p
    rcases p with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
      simp [act,printed,start] at ok <;> grind
  rintro (h|h|h)
  · refine ⟨replace 0,replace 8,by decide +kernel,'A','O',by decide +kernel,?_⟩
    simp [act,printed,start,h]
  · refine ⟨replace 11,replace 8,by decide +kernel,'I','O',by decide +kernel,?_⟩
    simp [act,printed,start,h]
  refine ⟨swap 0,replace 8,by decide +kernel,'A','O',by decide +kernel,?_⟩
  simp [act,printed,start,h]

theorem must {k : Key Char} {a b : List String} {r i : Nat}
    (n : near k) (h : complete k a b r i) : flipped k := by
  have small := (Only.nearest k).2
  have bound := lower h
  rcases (readings k).mp n with u|u|u
  · have := small.mpr (.inl u)
    omega
  · have := small.mpr (.inr u)
    omega
  exact u

end Zodiac.Typos
