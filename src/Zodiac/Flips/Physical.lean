import Zodiac.Flips.Statements

namespace Zodiac.Flips

open Rotation Grammar LastRow
open Inverse (atPos)

set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 4096

variable {w u v t r : Word} {x y : Char} {k : Key Char} {i j n : Nat} {b : Bool}

def regular (i j : Nat) := i < j → coordinate (projected i j)

instance (i j : Nat) : Decidable (regular i j) := by unfold regular; infer_instance

theorem small : ∀ i ∈ List.range 34, ∀ j ∈ List.range 34, regular i j := by
  decide +kernel

theorem whereNine (a : i < j) (b : j < 34) : coordinate (projected i j) :=
  small i (List.mem_range.mpr (by omega)) j (List.mem_range.mpr b) a

theorem atMap (h : i < u.length) (k : Key Char) :
    atPos (u.map k) i = k (atPos u i) := by
  simp [atPos,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,
    List.getElem?_eq_getElem (show i < (u.map k).length by simpa)]

def prefixOK (u : Word) :=
  3 ≤ u.length ∧ atPos u 1 ≠ 'S' ∧ atPos u 2 ≠ 'S' ∧ (atPos u 0 = 'S' → atPos u 1 ≠ 'N')

instance (u : Word) : Decidable (prefixOK u) := by unfold prefixOK; infer_instance

theorem fronts : ∀ d : Bool, ∀ a ∈ pieces d, prefixOK a := by
  intro d
  cases d <;> decide +kernel

theorem restrictions (hp : paper w) : w.length = 17 ∧ prefixOK w := by
  rcases hp with hw | ⟨c,rfl⟩
  · obtain ⟨l,d,a,ha,s,_,v,_,rfl⟩ := hw
    obtain ⟨length,one,two,zero⟩ := fronts d a ha
    refine ⟨l,?_,?_⟩
    · omega
    rw [List.append_assoc,before (show 1 < a.length by omega),before (show 2 < a.length by omega),
      before (show 0 < a.length by omega)]
    exact ⟨one,two,zero⟩
  exact ⟨rfl,show 3 ≤ 17 by decide,show 'A' ≠ 'S' by decide,show 'D' ≠ 'S' by decide,
    fun h => False.elim ((show 'R' ≠ 'S' by decide) h)⟩

theorem conflict (hc : coordinate u) (hp : paper w) (h : u.map k = w ++ suffix) : False := by
  obtain ⟨l,nine,hh⟩ := hc
  obtain ⟨len,_,one,two,zero⟩ := restrictions hp
  have end9 := congrArg (fun x => atPos x 31) h
  change atPos (u.map k) 31 = atPos (w ++ suffix) 31 at end9
  rw [atMap (by omega),nine,after (by omega),len] at end9
  change k '9' = 'S' at end9
  have top : ∀ n, n < 3 → k (atPos u n) = atPos w n := by
    intro n hn
    rw [← atMap (show n < u.length by omega) k, h, before (by omega)]
  rcases hh with a | a | ⟨a,c,d⟩
  · exact one ((top 1 (by decide)).symm.trans (by rw [a,end9]))
  · exact two ((top 2 (by decide)).symm.trans (by rw [a,end9]))
  have q := zero ((top 0 (by decide)).symm.trans (by rw [a,end9]))
  have e : k (atPos u 20) = atPos (w ++ suffix) 20 := by rw [← atMap (show 20 < u.length by omega) k,h]
  rw [d,after (by omega),len] at e
  exact q ((top 1 (by decide)).symm.trans (by rw [c]; exact e))

theorem physical : Physical :=
  ⟨Reversal.file,fun _ _ a b _ hp _ => conflict (whereNine a b) hp⟩

end Zodiac.Flips
