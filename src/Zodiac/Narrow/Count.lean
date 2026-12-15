import Zodiac.Narrow.Domain

namespace Zodiac.Narrow

open Rotation Counting

theorem injective {b n k c m l : Char} (eq : template b n k = template c m l) :
    b = c ∧ n = m ∧ k = l := by
  simp [template] at eq
  grind

theorem sizes : ∀ b ∈ spare, (third.erase b).length = 17 ∧ (sixth.erase b).length = 21 :=
  by decide +kernel

def layer (b n : Char) (w : Word) := ∃ k ∈ sixth.erase b, template b n k = w
def block (b : Char) (w : Word) := ∃ n ∈ third.erase b, layer b n w

theorem countLayer (b n : Char) (hb : b ∈ spare) : Size (layer b n) 21 := by
  have grid := Size.constant (List.erase_sublist.nodup limits.2.1)
    (fun k w => template b n k = w)
    (fun k _ => Size.single _) (fun _ _ _ _ _ a d => (injective (a.trans d.symm)).2.2)
    (xs := sixth.erase b)
  rwa [(sizes _ hb).2] at grid

theorem countBlock (b : Char) (hb : b ∈ spare) : Size (block b) 357 := by
  have grid := Size.constant (List.erase_sublist.nodup limits.1) (layer b)
    (fun n _ => countLayer b n hb) (by
      rintro _ _ _ _ _ ⟨_,_,a⟩ ⟨_,_,d⟩
      exact (injective (a.trans d.symm)).2.1) (xs := third.erase b)
  rwa [(sizes _ hb).1] at grid

theorem count : Count := by
  have all : Size rows 6069 := Size.constant limits.2.2 block countBlock (by
    rintro _ _ _ _ _ ⟨_,_,_,_,a⟩ ⟨_,_,_,_,d⟩
    exact (injective (a.trans d.symm)).1)
  exact all.transport fun w => (exactRows w).symm

end Zodiac.Narrow
