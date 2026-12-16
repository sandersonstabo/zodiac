import Zodiac.Marginal.Pair

namespace Zodiac.Marginal

theorem mainLine (xs : List Nat) (w : Table) (i : Nat) (nd : xs.Nodup) (hi : i ∈ xs) :
    total xs (entry w i i) = w.ekh i + w.ek i * total (xs.erase i) w.h := by
  rw [pick xs _ i hi]
  have off := replace (xs.erase i) (entry w i i) (fun k => w.ek i * w.h k)
    (fun k hk => by simp [entry,outside xs i k nd hk])
  rw [off,times]
  simp [entry]

theorem sideLine (xs : List Nat) (w : Table) (i j : Nat) (nd : xs.Nodup)
    (hi : i ∈ xs) (hj : j ∈ xs.erase i) :
    total xs (entry w i j) =
      w.eh i * w.k j + w.e i *
        total (xs.erase i) (fun k => if k = j then w.kh j else w.k j * w.h k) := by
  rw [pick xs _ i hi]
  have ne := outside xs i j nd hj
  have off := replace (xs.erase i) (entry w i j)
    (fun k => w.e i * (if k = j then w.kh j else w.k j * w.h k))
    (fun k hk => by simp [entry,ne,outside xs i k nd hk])
  rw [off,times]
  simp [entry,ne]

theorem triple : Triple := by
  intro xs w i nd hi
  unfold full fast
  rw [pick xs _ i hi,mainLine xs w i nd hi]
  let ys := xs.erase i
  let s := fun j => total ys (fun k => if k = j then w.kh j else w.k j * w.h k)
  have rest := replace ys (fun j => total xs (entry w i j))
    (fun j => w.eh i * w.k j + w.e i * s j)
    (fun j hj => sideLine xs w i j nd hi hj)
  rw [rest,plus,times,times]
  unfold s
  rw [exclusion ys w.k w.h w.kh (nd.erase i)]
  simp only [ys,Nat.add_assoc]

theorem entire : Entire := by
  intro xs w nd
  exact replace xs _ _ (triple xs w · nd ·)

end Zodiac.Marginal
