import Zodiac.Runs.Lengths

namespace Zodiac.Runs

open Rotation

def trial (s : String) : Key Char :=
  fun c => match c with
  | 'A' => s.toList.getD 0 'P'
  | 'E' => s.toList.getD 1 'P'
  | 'N' => s.toList.getD 2 'P'
  | 'z' => s.toList.getD 3 'P'
  | 'M' => s.toList.getD 4 'P'
  | '[' => s.toList.getD 5 'P'
  | 'f' => s.toList.getD 6 'P'
  | 'k' => s.toList.getD 7 'P'
  | 'L' => s.toList.getD 8 'P'
  | 'P' => s.toList.getD 9 'P'
  | '0' => 'K'
  | 'K' => 'L'
  | 'C' => 'M'
  | '9' => 'N'
  | 'O' => 'O'
  | _ => 'P'

def examples : List String := [
  "ABCDEFGHIJ", "BBCDEBGHIJ", "ABCDAFBHIJ", "ABCAEFGHIB",
  "BBCDCFGHIJ", "ABCCEFGHBJ", "ABCDCFDHIJ", "FBCDCFGHIJ",
  "ABCCEFGHFJ", "ABCDECGHIJ", "EBCDEEGHIJ", "ABCCAFBHBJ",
  "ABCCAFBHFJ", "ABCDACBHIJ", "ABCDAABHIJ", "FBCFCFGHIB",
  "ABCDECGBIJ", "BBCDCFDHIJ", "DBCDECGHIJ", "FBCDCFDHIJ",
  "EBCCEEGHBJ", "BBCDCBGHIJ", "ABCDACBBIJ", "ABCCAABHBJ",
  "ABCAECGHIB", "DBCDECGBIJ", "BBCDCBDHIJ", "ABCAECGBIB"]

def certificate (x y : Word) : Prop :=
  let cycle := (y ++ x).eraseDups
  cycle.Nodup ∧ List.IsInfix x (copies cycle 3) ∧ List.IsInfix y (copies cycle 3)

instance (x y : Word) : Decidable (certificate x y) := by
  unfold certificate
  infer_instance

def good (k : Key Char) : Prop :=
  ∀ a ∈ ((z13 ++ z32).map k).eraseDups, a ∈ Partial.alphabet ∧
    certificate (project k a z13) (project k a z32)

instance (k : Key Char) : Decidable (good k) := by unfold good; infer_instance

theorem accepted {k : Key Char} (ok : good k) : alphabetic k ∧ Cycling k := by
  constructor
  · intro a seen
    exact (ok _ (List.mem_eraseDups.mpr (List.mem_map_of_mem seen))).1
  intro a
  by_cases has : a ∈ (z13 ++ z32).map k
  · obtain ⟨-,hd,l,r⟩ := ok _ (List.mem_eraseDups.mpr has)
    exact ⟨_,hd,⟨3,l⟩,3,r⟩
  have nil : ∀ text : Word, text ⊆ z13 ++ z32 → project k a text = [] := by
    intro text part
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro s seen
    obtain ⟨mem,e⟩ := List.mem_filter.mp seen
    exact has (List.mem_map.mpr ⟨s,part mem,of_decide_eq_true e⟩)
  rw [nil _ (fun _ h => List.mem_append_left _ h),nil _ (fun _ h => List.mem_append_right _ h)]
  exact ⟨[],.nil,⟨0,[],[],rfl⟩,0,[],[],rfl⟩

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 2048

theorem sample : ∀ s ∈ examples, good (trial s) := by decide +kernel

theorem table : examples.map (fun s => hits (trial s)) = families := by decide +kernel

theorem first : simple (trial "ABCDEFGHIJ") := by unfold simple; decide +kernel

end Zodiac.Runs
