import Zodiac.Multiplicity.Fill

namespace Zodiac.Multiplicity

open Rotation Partial Clues

theorem decomposition (s : Word) :
    Remaining s (recurring s ++ once s) ∧ recurring s ⊆ repeats ∧ ∀ i ∈ once s, i ∉ repeats := by
  have sub : repeats ⊆ z32 := by decide +kernel
  have r : recurring s ⊆ repeats := List.filter_sublist.subset
  have simple : ∀ i ∈ once s, i ∉ repeats := by
    intro i hi
    simp [once] at hi
    exact hi.2.2
  have n : (once s).Nodup := by
    have u : (z32.filter fun i => !repeats.contains i).Nodup := by decide +kernel
    unfold once
    rw [← List.filter_filter]
    exact List.filter_sublist.nodup u
  refine ⟨⟨List.nodup_append.mpr ⟨List.filter_sublist.nodup (by decide +kernel),n,?_⟩,?_⟩,r,simple⟩
  · rintro a ha b hb rfl
    exact simple _ hb (r ha)
  intro j
  by_cases repeated : j ∈ repeats
  · simp [recurring,once,repeated,sub repeated]
  simp [recurring,once,repeated]

theorem initial {m : Mask} {k : Key Char} (named : values m ⊆ Interior.labels)
    (upper : Upper k z13) (valid : Cycling k) (agreement : Matches k m) : Part (frozen m) k := by
  have subset : z13 ⊆ frozen m := fun _ hi => List.mem_append_left _ hi
  refine ⟨subset,?_,?_⟩
  · intro i hi
    rcases List.mem_append.mp hi with x | y
    · exact upper i x
    obtain ⟨v,hv⟩ := sign_iff.mp y
    have allowed : k i = v := agreement (i,v) hv
    rw [allowed]
    exact (show Interior.labels ⊆ alphabet by decide +kernel) (named (value_iff.mpr ⟨i,hv⟩))
  intro a
  have eq (w : Word) :
      (project k a w).filter (frozen m).contains = project k a (retain (frozen m) w) := by
    simp [project,retain,List.filter_filter,Bool.and_comm]
  have original : retain (frozen m) z13 = z13 :=
    List.filter_eq_self.mpr (fun _ h => by simpa using subset h)
  have h := filter_common (frozen m).contains (valid a)
  rwa [eq,eq,original] at h

theorem variableBound : Variable := by
  intro m named k upper valid agreement
  have partialKey := initial named upper valid agreement
  obtain ⟨whole,recur,single⟩ := decomposition (frozen m)
  have all := both (options := pool k) partialKey whole recur single (distinct _ _) (poolSafe agreement named)
  rw [poolCount] at all
  apply all.widen
  rintro w ⟨l,still,allowed,ok,rfl⟩
  refine ⟨l,List.map_congr_left (fun i hi => still i (partialKey.1 hi)),?_,ok,allowed,rfl⟩
  intro q hq
  exact (still q.1 (List.mem_append_right _ (List.mem_map_of_mem hq))).trans (agreement q hq)

end Zodiac.Multiplicity
