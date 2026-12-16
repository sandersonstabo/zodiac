import Zodiac.Sections.Masks

namespace Zodiac.Sections

open Rotation Runs Window Inverse
open Conjunction (begins target)
open Attestation (utterance lexicon second)
open Outside (beginning ending exact relaxed)
open Unlink (pair joint third fourth links free)
open Forward (Near edits clean)

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend two : Bool} {p q u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char} {ws vs ls rs : List Word}

def batch (i j : Nat) := ((tasks i).drop (4*j) |>.take 4).all (check i)

theorem group0_0 : batch 0 0 = true := by decide +kernel
theorem group0_1 : batch 0 1 = true := by decide +kernel
theorem group0_2 : batch 0 2 = true := by decide +kernel
theorem group0_3 : batch 0 3 = true := by decide +kernel
theorem group0_4 : batch 0 4 = true := by decide +kernel
theorem group0_5 : batch 0 5 = true := by decide +kernel
theorem group0_6 : batch 0 6 = true := by decide +kernel
theorem group0_7 : batch 0 7 = true := by decide +kernel

theorem group1_0 : batch 1 0 = true := by decide +kernel
theorem group1_1 : batch 1 1 = true := by decide +kernel
theorem group1_2 : batch 1 2 = true := by decide +kernel
theorem group1_3 : batch 1 3 = true := by decide +kernel
theorem group1_4 : batch 1 4 = true := by decide +kernel
theorem group1_5 : batch 1 5 = true := by decide +kernel
theorem group1_6 : batch 1 6 = true := by decide +kernel
theorem group1_7 : batch 1 7 = true := by decide +kernel

theorem group2_0 : batch 2 0 = true := by decide +kernel
theorem group2_1 : batch 2 1 = true := by decide +kernel
theorem group2_2 : batch 2 2 = true := by decide +kernel
theorem group2_3 : batch 2 3 = true := by decide +kernel
theorem group2_4 : batch 2 4 = true := by decide +kernel
theorem group2_5 : batch 2 5 = true := by decide +kernel
theorem group2_6 : batch 2 6 = true := by decide +kernel
theorem group2_7 : batch 2 7 = true := by decide +kernel
theorem group2_8 : batch 2 8 = true := by decide +kernel

theorem group3_0 : batch 3 0 = true := by decide +kernel
theorem group3_1 : batch 3 1 = true := by decide +kernel
theorem group3_2 : batch 3 2 = true := by decide +kernel
theorem group3_3 : batch 3 3 = true := by decide +kernel
theorem group3_4 : batch 3 4 = true := by decide +kernel
theorem group3_5 : batch 3 5 = true := by decide +kernel
theorem group3_6 : batch 3 6 = true := by decide +kernel
theorem group3_7 : batch 3 7 = true := by decide +kernel
theorem group3_8 : batch 3 8 = true := by decide +kernel

end Zodiac.Sections
