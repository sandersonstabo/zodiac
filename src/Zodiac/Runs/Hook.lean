import Zodiac.Runs.Sizes

namespace Zodiac.Runs

open Rotation

variable {k : Key Char}

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048

theorem differentM (abc : alphabetic k) (cy : Cycling k) (ok : robust k) :
    k 'N' ≠ k 'M' := by
  intro nm
  have a : k 'N' ≠ k 'A' := prevent cy (by decide +kernel) (by decide +kernel)
  have h : k 'N' ≠ k '[' := fun eq => (twoExclusions _ cy eq).1 nm
  have o : k '0' ≠ k 'M' := prevent cy (by decide +kernel) (by decide +kernel)
  apply mTail abc ok 'N' (by decide)
  simp [z13,symbols,project,← nm,Ne.symm a,Ne.symm h,show k '0' ≠ k 'N' by grind]

theorem lockN (abc : alphabetic k) (cy : Cycling k) (ok : robust k)
    (nh : k 'N' = k '[') : k 'K' = k 'N' ∧ k 'N' = 'L' := by
  have a : k 'N' ≠ k 'A' := prevent cy (by decide +kernel) (by decide +kernel)
  have e : k 'N' ≠ k 'E' := prevent cy (by decide +kernel) (by decide +kernel)
  have o : k '0' ≠ k 'N' := prevent cy (by decide +kernel) (by decide +kernel)
  obtain ⟨m,z⟩ := twoExclusions _ cy nh
  have part : k 'K' = k 'N' := by
    by_cases hit : k 'K' = k 'N'
    · exact hit
    have proj : project k (k 'N') z13 = ['N','[','N'] := by
      simp [project,z13,symbols,Ne.symm a,Ne.symm e,Ne.symm z,Ne.symm m,o,← nh,hit]
    exact (noTwo abc (by decide +kernel : 'N' ∈ z13) (identified ok proj
      (loopSize (w := ['N','[']) (by decide +kernel) (by decide +kernel)))).elim
  have proj : project k (k 'N') z13 = ['N','K','[','N'] := by
    simp [project,z13,symbols,Ne.symm a,Ne.symm e,Ne.symm z,Ne.symm m,o,← nh,part]
  have count : Sizes (k 'N') 3 :=
    identified ok proj (loopSize (w := ['N','K','[']) (by decide +kernel) (by decide +kernel))
  exact ⟨part,(rates _ (abc 'N' (by decide +kernel))).2.2.1 count⟩

theorem differentA (abc : alphabetic k) (cy : Cycling k) (ok : robust k)
    (nh : k 'N' = k '[') : k 'A' ≠ k 'M' := by
  intro am
  have m := (twoExclusions _ cy nh).1
  have o : k '0' ≠ k 'M' := prevent cy (by decide +kernel) (by decide +kernel)
  apply mTail abc ok 'A' (by decide)
  simp [z13,symbols,project,← nh,am,m,o]

theorem lockA (abc : alphabetic k) (cy : Cycling k) (ok : robust k)
    (nh : k 'N' = k '[') : k 'E' ≠ k 'A' ∧ k 'z' ≠ k 'A' ∧ Sizes (k 'A') 1 := by
  obtain ⟨part,n⟩ := lockN abc cy ok nh
  have m := differentA abc cy ok nh
  have a : k 'N' ≠ k 'A' := prevent cy (by decide +kernel) (by decide +kernel)
  have o : k '0' ≠ k 'A' := prevent cy (by decide +kernel) (by decide +kernel)
  have fail := noTwo abc (by decide +kernel : 'A' ∈ z13)
  by_cases e : k 'E' = k 'A' <;> by_cases z : k 'z' = k 'A'
  · have proj : project k (k 'A') z13 = ['A','E','z','A'] := by
      simp [project,z13,symbols,a,o,Ne.symm m,← nh,part,e,z]
    have count : Sizes (k 'A') 3 :=
      identified ok proj (loopSize (w := ['A','E','z']) (by decide +kernel) (by decide +kernel))
    have same := (rates _ (abc 'A' (by decide +kernel))).2.2.1 count
    exact (a (n.trans same.symm)).elim
  · have proj : project k (k 'A') z13 = ['A','E','A'] := by
      simp [project,z13,symbols,a,o,Ne.symm m,← nh,part,e,z]
    exact (fail (identified ok proj
      (loopSize (w := ['A','E']) (by decide +kernel) (by decide +kernel)))).elim
  · have proj : project k (k 'A') z13 = ['A','z','A'] := by
      simp [project,z13,symbols,a,o,Ne.symm m,← nh,part,e,z]
    exact (fail (identified ok proj
      (loopSize (w := ['A','z']) (by decide +kernel) (by decide +kernel)))).elim
  have proj : project k (k 'A') z13 = ['A','A'] := by
    simp [project,z13,symbols,a,o,Ne.symm m,← nh,part,e,z]
  exact ⟨e,z,identified ok proj (loopSize (w := ['A']) (by decide +kernel) (by decide +kernel))⟩

end Zodiac.Runs
