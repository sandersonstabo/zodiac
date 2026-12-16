import Zodiac.Anchors.Lower
import Zodiac.Interior.Checks

namespace Zodiac.Anchors

open Rotation Clues Interior Partial

structure Example where
  marks : Mask
  window : Mask

def under (m : Mask) (b : Mask) := (b.filter fun p => !m.contains p).length

theorem cost {k : Key Char} {m : Mask} (h : Matches k m) (b : Mask) :
    mismatches k b ≤ under m b := by
  induction b with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    unfold mismatches under at ih ⊢
    by_cases hp : p ∈ m
    · simp [hp,h p hp]
      exact ih
    simp [hp] at ih ⊢
    split <;> omega

def certificate (w : Example) (s l : Nat) (b : Mask) :=
  ok w.marks ∧ w.window ∈ options ∧ under w.marks b ≤ s ∧ under w.marks w.window ≤ l

instance (w : Example) (s l : Nat) (b : Mask) : Decidable (certificate w s l b) := by
  unfold certificate
  infer_instance

theorem witness {w : Example} {s l : Nat} {b : Mask}
    (valid : certificate w s l b) : Budget b s l := by
  obtain ⟨ok,mem,small,large⟩ := valid
  obtain ⟨k,cyc,known,_⟩ := realize ok
  exact ⟨k,cyc,Nat.le_trans (cost known _) small,_,mem,Nat.le_trans (cost known _) large⟩

def sample (s t : String) (r i : Nat) : Example :=
  let window := if r < i then place radians inches (r-1) (i-r-7)
                else place inches radians (i-1) (r-i-6)
  ⟨s.toList.zip t.toList,window⟩

def a := sample "AENz0KM[8?ORTGX6FDVj%" "BIMNOTBRRADIANSINCHES" 12 19
def b := sample "AENz0KM[f?OC9J|#" "AAMNOTDRINSINCHE" 8 1
def c := sample "AENz0KM[8ORGX6FDVj%" "AIMNOTARRDINSINCHES" 12 19
def d := sample "AENz0KM[#kf8ORTG" "AIMAOTNIRDSICHES" 5 12
def e := sample "AENz0KM[#kf8ORTG" "AIMAOTNRRDSICHES" 5 12

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem enlarge {s l x y : Nat} {m : Mask} (v : Budget m x y)
    (hs : x ≤ s) (hl : y ≤ l) : Budget m s l := by
  obtain ⟨k,hk,p,t,ht,q⟩ := v
  exact ⟨k,hk,Nat.le_trans p hs,t,ht,Nat.le_trans q hl⟩

theorem six : Six := by
  intro s l
  constructor
  · rintro ⟨k,hk,p,m,hm,q⟩
    have h := lower hk hm
    omega
  intro bounds
  by_cases i : 2 ≤ s
  · exact enlarge (witness (w := a) (s := 2) (l := 0) (by decide +kernel)) i (by omega)
  exact enlarge (witness (w := b) (s := 1) (l := 1) (by decide +kernel)) bounds.1 (by omega)

theorem eleven : Eleven := by
  intro s l
  constructor
  · rintro ⟨k,hk,p,m,hm,q⟩
    have h := lower hk hm
    omega
  intro bounds
  by_cases i : 4 ≤ s
  · exact enlarge (witness (w := a) (s := 4) (l := 0) (by decide +kernel)) i (by omega)
  by_cases j : 2 ≤ s
  · exact enlarge (witness (w := b) (s := 2) (l := 1) (by decide +kernel)) j (by omega)
  exact enlarge (witness (w := d) (s := 1) (l := 2) (by decide +kernel)) bounds.1 (by omega)

theorem thirteen : Thirteen := by
  intro s l
  constructor
  · rintro ⟨k,hk,p,m,hm,q⟩
    have h := lower hk hm
    omega
  intro bounds
  by_cases i : 4 ≤ s
  · exact enlarge (witness (w := a) (s := 4) (l := 0) (by decide +kernel)) i (by omega)
  by_cases j : 3 ≤ s
  · exact enlarge (witness (w := b) (s := 3) (l := 1) (by decide +kernel)) j (by omega)
  by_cases k : 2 ≤ s
  · exact enlarge (witness (w := c) (s := 2) (l := 2) (by decide +kernel)) k (by omega)
  exact enlarge (witness (w := e) (s := 1) (l := 3) (by decide +kernel)) bounds.1 (by omega)

end Zodiac.Anchors
