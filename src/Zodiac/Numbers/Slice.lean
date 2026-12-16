import Zodiac.Numbers.Remainder
import Zodiac.Numbers.Proof
import Zodiac.Free.Count

namespace Zodiac.Numbers

open Free Counting Clues

def flexible := ['9','L','P','W']
def choices (i : Char) :=
  if i ∈ flexible then row 20 'S' i else [exampleKey i]

def demands := marks 20 ++ before 8 "TWESTY" ++ before 19 "THREE"

set_option maxRecDepth 8192
set_option maxHeartbeats 24000000

theorem covered : ∀ i ∈ pack, i ∉ flexible → (i,exampleKey i) ∈ demands := by decide +kernel

theorem spelled {k : Key Char} (ok : allowed k) : Matches k demands := by
  obtain ⟨r,a,b,h,hp,le⟩ := ok
  obtain ⟨rfl,rfl,rfl⟩ := (minimum.2 r a b hp).mp ⟨k,h,le⟩
  have agree := ((rule k 20).mp h).2.2.1
  obtain ⟨least,same⟩ := first k 20 h "TWENTY" hp.2.1 hp.2.2.2.1
  unfold changes at le
  have eq := (same (by omega)).2
  change [k 'J',k '|',k '#',k 'O',k 'k',k '['] = ['T','W','E','S','T','Y'] at eq
  have other : mismatches k (before (20-1) "THREE") = 0 := by omega
  change mismatches k [('R','T'),('T','H'),('G','R'),('X','E'),('6','E')] = 0 at other
  simp [mismatches] at other
  simp at eq
  intro p hp
  rcases List.mem_append.mp hp with h₁|h₂
  · rcases List.mem_append.mp h₁ with hit|h₁
    · exact agree _ hit
    change p ∈ [('J','T'),('|','W'),('#','E'),('O','S'),('k','T'),('[','Y')] at h₁
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h₁
    rcases h₁ with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [eq]
  change p ∈ [('R','T'),('T','H'),('G','R'),('X','E'),('6','E')] at h₂
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h₂
  rcases h₂ with rfl|rfl|rfl|rfl|rfl <;> simp [other]

theorem narrow {k : Key Char} (h : allowed k) : Grid pack choices k := by
  have agree := spelled h
  obtain ⟨r,a,b,h,hp,le⟩ := h
  obtain ⟨rfl,rfl,rfl⟩ := (minimum.2 r a b hp).mp ⟨k,h,le⟩
  have useRow := enterRow ((rule _ _).mp h)
  have fixedC : k 'C' = 'S' := agree ('C','S') (by decide +kernel)
  rw [fixedC] at useRow
  intro i hi
  unfold choices
  split
  · exact useRow _ hi
  next off => exact List.mem_singleton.mpr (agree _ (covered i hi off))

theorem contained : ∀ i ∈ pack, ∀ c ∈ choices i, c ∈ row 20 'S' i := by decide +kernel

theorem broad {k : Key Char} (g : Grid pack choices k) : conforms k 20 :=
  leave (by decide +kernel) (by decide +kernel) (fun i hi => contained i hi _ (g i hi))

end Zodiac.Numbers
