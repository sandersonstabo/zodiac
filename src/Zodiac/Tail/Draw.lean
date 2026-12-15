import Zodiac.Tail.Statements
import Zodiac.Columns.Population

namespace Zodiac.Tail

open Rotation Counting

def draw (w : Word) : Nat → List Word
  | 0 => [[]]
  | n+1 => w.eraseDups.flatMap (fun c => (draw (w.erase c) n).map (c :: ·))

theorem drawing (n : Nat) (w v : Word) (hw : w.length = n) : v ∈ draw w n ↔ v.Perm w := by
  induction n generalizing w v with
  | zero =>
    have h := List.length_eq_zero_iff.mp hw
    subst w
    simp only [draw,List.mem_singleton]
    exact ⟨fun e => e ▸ List.Perm.refl _,List.Perm.eq_nil⟩
  | succ n ih =>
    rw [draw,List.mem_flatMap]
    constructor
    · rintro ⟨c,hc,hv⟩
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
      have h := List.mem_eraseDups.mp hc
      have len : (w.erase c).length = n := by rw [List.length_erase_of_mem h,hw];rfl
      exact (List.Perm.cons _ ((ih _ _ len).mp hu)).trans (List.perm_cons_erase h).symm
    · intro hv
      cases v with
      | nil => simp [← hv.length_eq] at hw
      | cons c u =>
        have h : c ∈ w := hv.mem_iff.mp (by simp)
        have len : (w.erase c).length = n := by rw [List.length_erase_of_mem h,hw];rfl
        refine ⟨c,List.mem_eraseDups.mpr h,List.mem_map.mpr ⟨u,?_,rfl⟩⟩
        exact (ih _ _ len).mpr (hv.trans (List.perm_cons_erase h)).cons_inv

def pool (w : Word) := draw w w.length

theorem complete (w v : Word) : v ∈ pool w ↔ v.Perm w := drawing _ w v rfl

def es := "6EW6E".toList
def isigns := "9Uk".toList
def ts := "IHI".toList
def hs := "M)".toList
def options := cartesian (pool es) (cartesian (pool isigns) (cartesian (pool ts) (pool hs)))

theorem exposed : actual = (es,isigns,ts,hs) := by decide +kernel

theorem member (v : Choice) : v ∈ options ↔ Allowed v := by
  simp only [options,cartesianMem,complete,Allowed,exposed]

theorem unique : options.Nodup := by
  exact cartesianNd (by decide +kernel) (cartesianNd (by decide +kernel)
    (cartesianNd (by decide +kernel) (by decide +kernel)))

theorem size : Size Allowed 1080 := by
  refine ⟨options,unique,?_,member⟩
  simp only [options,cartesianLen]
  decide +kernel

end Zodiac.Tail
