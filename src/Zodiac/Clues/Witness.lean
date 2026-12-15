import Zodiac.Clues.Cost

namespace Zodiac.Clues

open Rotation

def lookup (book : String) (c : Char) : Char :=
  book.toList.getD ((z13 ++ z32).eraseDups.idxOf c) ' '

def Example (k : Key Char) (samples : List String) : Prop :=
  ∀ a ∈ (z13 ++ z32).eraseDups.map k, ∃ s ∈ samples,
    s.toList.Nodup ∧ List.IsInfix (project k a z13) (copies s.toList 3) ∧
    List.IsInfix (project k a z32) (copies s.toList 3)

instance (k : Key Char) (samples : List String) : Decidable (Example k samples) := by
  unfold Example
  infer_instance

theorem demonstrates {k : Key Char} {samples : List String} (h : Example k samples) : Cycling k := by
  intro a
  by_cases seen : a ∈ (z13 ++ z32).eraseDups.map k
  · obtain ⟨s,_,unique,left,right⟩ := h a seen
    exact ⟨_,unique,⟨3,left⟩,⟨3,right⟩⟩
  · have empty (xs : Word) (sub : xs ⊆ z13 ++ z32) : project k a xs = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro c hc
      have ne : k c ≠ a := fun eq => seen (List.mem_map.mpr ⟨c,List.mem_eraseDups.mpr (sub hc),eq⟩)
      simp [ne]
    rw [empty z13 (fun _ h => List.mem_append_left _ h),
        empty z32 (fun _ h => List.mem_append_right _ h)]
    exact ⟨[], by simp, ⟨0, [], [], rfl⟩, ⟨0, [], [], rfl⟩⟩

def first : Key Char := lookup "ALFREDNUHBBBRQDSBBBBBBBBBBIBCSBB"
def reversed : Key Char := lookup "BLFREDNUAQQQQJQQQQQIQCHQSRADISQQ"
def last : Key Char := lookup "ALFREDNUBSBBBQBBBBBBBBBBBBBBBJHJ"

def witness (a b : Word) (i g : Nat) := observations "ALFREDENEUMAN" "" ++ place a b i g

theorem witness_mem {a b : Word} {i g : Nat} (hi : i < 20) (hg : g < 20 - i) :
    witness a b i g ∈ promised a b := by
  apply List.mem_map_of_mem
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,
    List.mem_map_of_mem (List.mem_range.mpr hg)⟩

set_option maxRecDepth 9000
set_option maxHeartbeats 12000000

theorem firstCycle : Cycling first := by
  apply demonstrates (samples := ["A","9J|8?RTGX6FDV%PW","H","Kk","0","N","C","j","E","M","O","#z","fL","["])
  decide +kernel

theorem reversedCycle : Cycling reversed := by
  apply demonstrates (samples := ["jC","A","X","K%","0","N","6","TH","O","E","M","9J|#kf8?RGFPW","Vz","DL","["])
  decide +kernel

theorem lastCycle : Cycling last := by
  apply demonstrates (samples := ["A","CJ|#kf8?RTGX6FDVj%H","K","0","N","P","LW","E","M","O","z","9","["])
  decide +kernel

theorem neumanRotation : NeumanRotation := by
  exact ⟨⟨universal firstBound, first, firstCycle, witness angle distance 4 11,
            witness_mem (by decide +kernel) (by decide +kernel), by decide +kernel⟩,
         ⟨universal otherBound, reversed, reversedCycle, witness distance angle 15 0,
            witness_mem (by decide +kernel) (by decide +kernel), by decide +kernel⟩,
         ⟨universal endingBound, last, lastCycle, observations "ALFREDENEUMAN" "INCHES",
            by simp, by decide +kernel⟩⟩

end Zodiac.Clues
