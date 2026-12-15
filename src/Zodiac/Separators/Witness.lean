import Zodiac.Separators.Frame

namespace Zodiac.Separators

open Rotation Clues

set_option maxRecDepth 12000
set_option maxHeartbeats 18000000

def examples : List (String × List String) :=
  [("DCFE BIANGBBB_RANSBNCHESNCHESHSB",["A","GVE","N","6%z","0","KJ|#RW","M","[f","C8TD","9","O","k","?FHP","XjL"]),
   ("DFGC BIASSBBB_RANSBBNCHESNCHENHE",["A","E","N","Xjz","0","KJ|#RT","M","[f","C9?D","O","k","8GVL","6%P","FHW"]),
   ("DSFG BIAEJBBB_RANSBBBNCHESNCHBBB",["A","?VE","N","z","0","KJ|#RTGLPW","M","[f","CD","9","O","k","8Xj","6%","FH"]),
   ("DEFG BIAHJBBB_RANSBBBBNCHESNCSBB",["A","VE","N","z","0","KJ|#RTGXPW","M","[f","CD","9","O","k","86%","?jL","FH"]),
   ("DHFS BIACGBBB_RANSBBBBBNCHESNEBB",["A","VE","N","?%z","0","KJ|#RTGX6PW","M","[f","CD","9","O","k","8FH","jL"]),
   ("DNFH BIAGJBBB_RANSBBBBBBBBBBBCES",["A","8E","N","z","0","KJ|#RTGX6FDVj%H","M","[f","C","9","O","k","?W","L","P"])]

def insertI (k : Key Char) (i : Nat) : Key Char :=
  fun c => if c = z32.getD i ' ' then 'I' else k c

instance (k : Key Char) : Decidable (Spaces k) := by unfold Spaces; infer_instance
instance (k : Key Char) (m : Mask) : Decidable (Matches k m) := by unfold Matches; infer_instance

theorem sound : ∀ p ∈ examples, Example (lookup p.1) p.2 ∧ Spaces (lookup p.1) ∧ Matches (lookup p.1) frame := by
  decide +kernel

theorem covering : ∀ i ∈ starts, ∃ p ∈ examples, mismatches (lookup p.1) (tail i) = 1 ∧
    Spaces (insertI (lookup p.1) i) ∧ Matches (insertI (lookup p.1) i) frame ∧
    Matches (insertI (lookup p.1) i) (tail i) := by decide +kernel

theorem everyStart : EveryStart := by
  intro i lo hi
  obtain ⟨p,hp,cost,direct⟩ := covering _ (member lo hi)
  obtain ⟨ok,spaces,here⟩ := sound _ hp
  exact ⟨⟨_,demonstrates ok,spaces,here,cost⟩,⟨_,direct⟩⟩

theorem framedCost : FramedCost 1 := by
  obtain ⟨k,valid,spaces,h,exactCost⟩ := (everyStart 14 (by decide) (by decide)).1
  exact ⟨lower,k,valid,spaces,h,14,by decide,by decide,exactCost⟩

end Zodiac.Separators
