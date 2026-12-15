import Zodiac.Interior.Menus
import Zodiac.Interior.Optimal

namespace Zodiac.Interior

open Rotation Clues

def firstExtra := sample 'D' 'C' 'H' 'D'
def secondExtra := sample 'D' 'S' 'C' 'D'

def possible (k : Key Char) (menu : List Mask) :=
  ∃ m ∈ menu, ∀ q ∈ m, Gate k q

instance (k : Key Char) (menu : List Mask) : Decidable (possible k menu) := by
  unfold possible
  infer_instance

theorem test {k : Key Char} {menu row : List Mask} (all : Covers menu)
    (pm : menu.Perm row) (valid : CheckKey k) : possible k row := by
  obtain ⟨ext,free⟩ := eligible valid
  obtain ⟨m,hm,ok⟩ := all.2 k ext free
  exact ⟨m,pm.subset hm,gate (all.1 hm) ok⟩

theorem reorder {α : Type} [DecidableEq α] {row menu : List α} (nd : row.Nodup)
    (sub : row ⊆ menu) (len : row.length = menu.length) : menu.Perm row := by
  induction row generalizing menu with
  | nil =>
    have e : menu = [] := by simpa using len.symm
    rw [e]
  | cons a tail ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp nd
    have ha := sub (by simp : a ∈ a::tail)
    apply (List.perm_cons_erase ha).trans
    apply List.Perm.cons
    apply ih unique
    · intro b hb
      have ne : b ≠ a := fun e => fresh (e ▸ hb)
      exact (List.mem_erase_of_ne ne).mpr (sub (by simp [hb]))
    rw [List.length_erase_of_mem ha,← len,List.length_cons]
    omega

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem screen : ∀ a ∈ choices₁, ∀ b ∈ choices₂, ∀ x ∈ choices₃, ∀ y ∈ choices₄,
    possible firstExtra [a,b,x,y] → possible secondExtra [a,b,x,y] → [a,b,x,y] ∈ menus := by
  decide +kernel

theorem listed {menu : List Mask} (all : Covers menu) (size : menu.length = 4) :
    ∃ row ∈ menus, menu.Perm row := by
  obtain ⟨a,ha,ca⟩ := hit all one
  obtain ⟨b,hb,cb⟩ := hit all two
  obtain ⟨x,hx,cx⟩ := hit all threeCases
  obtain ⟨y,hy,cy⟩ := hit all fourCases
  have sub : [a,b,x,y] ⊆ menu := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> assumption
  have pm := reorder (separate a ca b cb x cx y cy) sub size.symm
  refine ⟨_,screen a ca b cb x cx y cy ?_ ?_,pm⟩
  · exact test all pm (by decide +kernel)
  exact test all pm (by decide +kernel)

end Zodiac.Interior
