import Zodiac.Tail.Draw

namespace Zodiac.Tail

open Rotation Counting Columns

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000

def eScore (w : Word) :=
  2 + (w.getD 0 ' ' != '6').toNat + (w.getD 3 ' ' != 'E').toNat
def iScore (w : Word) := (w.getD 0 ' ' != '9').toNat + (w.getD 2 ' ' == 'k').toNat
def tScore (w : Word) :=
  (w.getD 0 ' ' == 'I').toNat + (w.getD 1 ' ' == 'H').toNat + (w.getD 2 ' ' == 'I').toNat

def quick (v : Choice) := 4 + eScore v.1 + iScore v.2.1 + tScore v.2.2.1 + 1

def sameBlock (v : Choice) :=
  v.1.getD 4 ' ' == 'E' && v.2.2.1.getD 1 ' ' == 'H' && v.2.2.2.getD 0 ' ' == 'M'

theorem eTable : ∀ w ∈ pool es, support [1,3,7,9,11] w = eScore w := by decide +kernel
theorem iTable : ∀ w ∈ pool isigns, support [6,16,18] w = iScore w := by decide +kernel
theorem tTable : ∀ w ∈ pool ts, support [8,12,17] w = tScore w := by decide +kernel
theorem hTable : ∀ w ∈ pool hs, support [13,14] w = 1 := by decide +kernel

theorem agree (v : Choice) (h : v ∈ options) : score v = quick v := by
  simp only [options,cartesianMem] at h
  obtain ⟨e,i,t,a⟩ := h
  have fixed : support [2,4,5,10,15] "VXrq=".toList = 4 := by decide +kernel
  rw [score,fixed,eTable _ e,iTable _ i,tTable _ t,hTable _ a]
  rfl

theorem earlier : (part.drop 127).take 4 = "qEHM".toList := by decide +kernel

theorem same (v : Choice) : sameBlock v = true ↔ block v := by
  have four : (part.drop 127).take 4 = ['q','E','H','M'] := by rw [earlier];decide +kernel
  simp [block,sameBlock,four,and_assoc]

theorem measured {n : Nat} (f : Choice → Bool) (P : Choice → Prop)
    (eq : ∀ v ∈ options, f v = true ↔ P v) (length : (options.filter f).length = n) :
    Size (fun v => Allowed v ∧ P v) n := by
  refine ⟨options.filter f,List.Pairwise.filter _ unique,length,fun v => ?_⟩
  simp only [List.mem_filter,← member]
  exact and_congr_right (eq v)

theorem counts : Counts := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,earlier,rfl,?_,?_,size,?_,?_,?_⟩
  · rw [agree _ ((member actual).mpr ⟨.refl _,.refl _,.refl _,.refl _⟩),exposed]
    decide +kernel
  · rw [← same,exposed];decide +kernel
  · apply measured (fun v => decide (12 ≤ quick v))
    · intro v hv;rw [agree v hv];simp
    · decide +kernel
  · exact measured sameBlock _ (fun v _ => same v) (by decide +kernel)
  · apply measured (fun v => decide (12 ≤ quick v) && sameBlock v)
    · intro v hv
      rw [agree v hv]
      simp [same]
    · decide +kernel

end Zodiac.Tail
