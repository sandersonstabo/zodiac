import Zodiac.Spelling.Completion

namespace Zodiac.Spelling

open Rotation

def first (s : Char) := if s = 'A' then 'M' else 'A'
def second (s : Char) := if s = 'N' then 'M' else 'N'

def without (c : Char) (xs : Word) := (xs.erase c).erase c

def tail (s : Char) : Word :=
  without (second s) (without (first s) (without '0' (z13.erase s)))

theorem reserve : ∀ s ∈ z13, (z13.erase s).Perm
    ('0'::'0'::first s::first s::second s::second s::tail s) := by decide +kernel

theorem basis : Basis := by
  intro s xs w k shape sub
  have mem : s ∈ z13 := shape.subset (by simp)
  have pm := shape.erase s
  rw [List.erase_cons_head] at pm
  obtain ⟨extra,all⟩ := sub.exists_perm_append
  exact ⟨k '0',k (first s),k (second s),(tail s).map k ++ extra,
    all.trans (((pm.trans (reserve _ mem)).map k).append_right extra)⟩

theorem filter : Filter := by
  intro left right a b s k shape x y extra
  apply basis s (left ++ right) _ k (List.perm_middle.symm.trans shape)
  rw [List.map_append,x,y]
  exact (List.sublist_append_left a extra).append_right b

end Zodiac.Spelling
