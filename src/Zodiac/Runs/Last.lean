import Zodiac.Runs.Hook

namespace Zodiac.Runs

open Rotation

variable {k : Key Char}

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048

theorem occurrence {p : SizeProfile} (ok : shortFits k p) {b : Char}
    {w : Word} (nd : w.Nodup) (all : w ⊆ z13) (placed : ∀ a ∈ w, k a = b) : w.length ≤ p b := by
  obtain ⟨c,_,count,frag⟩ := ok b
  rw [← count]
  apply nd.length_le_of_subset
  intro a h
  exact mem_fragment frag (List.mem_filter.mpr ⟨all h,decide_eq_true (placed _ h)⟩)

theorem activeLetter {p : SizeProfile} (ok : shortFits k p) {a : Char}
    (seen : a ∈ z13) : 0 < p (k a) :=
  occurrence ok (w := [a]) (by simp) (by simp [seen]) (by simp)

theorem occupied {p : SizeProfile} (ok : shortFits k p) (eq : k 'E' = k 'z') :
    2 ≤ p (k 'E') :=
  occurrence ok (w := ['E','z']) (by decide +kernel) (by decide +kernel) (by simp [eq])

theorem singletonCircle (cy : Cycling k) (ok : robust k) : Sizes (k '0') 1 := by
  have proj : project k (k '0') z13 = ['0','0','0'] := by
    have eq : project k (k '0') z13 = retain ['0'] z13 := by
      apply List.filter_congr
      intro c hc
      by_cases same : k c = k '0'
      · have one := isolatedCircle _ cy c (List.mem_append_left _ hc) same
        simp [one]
      have ne : c ≠ '0' := by rintro rfl; contradiction
      simp [same,ne]
    rw [eq]
    decide +kernel
  apply repeatedSizes ok (w := ['0','0'])
  · rw [proj]; exact ⟨[],['0'],rfl⟩
  exact loopSize (w := ['0']) (by decide +kernel) (by decide +kernel)

theorem lockReadout (abc : alphabetic k) (cy : Cycling k) (ok : robust k)
    (nh : k 'N' = k '[') : locked k := by
  obtain ⟨part,l⟩ := lockN abc cy ok nh
  obtain ⟨ea,za,sa⟩ := lockA abc cy ok nh
  obtain ⟨nm,nz⟩ := twoExclusions _ cy nh
  have a := differentA abc cy ok nh
  have o : k '0' ≠ k 'M' := prevent cy (by decide +kernel) (by decide +kernel)
  have oa : k '0' ≠ k 'A' := prevent cy (by decide +kernel) (by decide +kernel)
  have oe : k '0' ≠ k 'E' := prevent cy (by decide +kernel) (by decide +kernel)
  have oz : k '0' ≠ k 'z' := prevent cy (by decide +kernel) (by decide +kernel)
  have em : k 'M' ≠ k 'E' := prevent cy (by decide +kernel) (by decide +kernel)
  have zm : k 'M' ≠ k 'z' := prevent cy (by decide +kernel) (by decide +kernel)
  have en : k 'N' ≠ k 'E' := prevent cy (by decide +kernel) (by decide +kernel)
  have sm : Sizes (k 'M') 1 := by
    have proj : project k (k 'M') z13 = ['M','M'] := by
      simp [project,z13,symbols,nm,a,o,Ne.symm em,Ne.symm zm,← nh,part]
    exact identified ok proj (loopSize (w := ['M']) (by decide +kernel) (by decide +kernel))
  refine ⟨l,part.trans l,nh.symm.trans l,by simp [o,a,Ne.symm oa],?_,?_,?_⟩
  · have i := (rates _ (abc 'A' (by decide +kernel))).1 sa
    have j := (rates _ (abc '0' (by decide +kernel))).1 (singletonCircle cy ok)
    have h := (rates _ (abc 'M' (by decide +kernel))).1 sm
    intro x hx
    simp at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  · intro x hx
    have one (c : Char) (mem : c ∈ z13) :=
      (rates _ (abc c (List.mem_append_left _ mem))).2.2.2.1
        (activeLetter ok.1 mem) (activeLetter ok.2 mem)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact ⟨one 'E' (by decide +kernel),by simp [ea,Ne.symm oe,Ne.symm em]; exact fun e => en (l.trans e.symm)⟩
    exact ⟨one 'z' (by decide +kernel),by simp [za,Ne.symm oz,Ne.symm zm]; exact fun e => nz (l.trans e.symm)⟩
  intro eq
  exact (rates _ (abc 'E' (by decide +kernel))).2.2.2.2
    (occupied ok.1 eq) (occupied ok.2 eq) (by rw [← l]; exact Ne.symm en)

theorem lastThree (abc : alphabetic k) (cy : Cycling k) (ok : robust k) {i j : Nat}
    (h : run k i j 3) : (i,j) = (10,7) ∧ locked k := by
  have loc := three cy h
  simp [trios] at loc
  rcases loc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (differentM abc cy ok (h.2.2 2 (by decide))).elim
  · have hook : k 'N' = k '[' := h.2.2 1 (by decide)
    exact ((lockA abc cy ok hook).2.1 (h.2.2 2 (by decide))).elim
  · exact (differentM abc cy ok (h.2.2 1 (by decide))).elim
  exact ⟨rfl, lockReadout abc cy ok (h.2.2 0 (by decide))⟩

theorem robustThree : RobustThree := by
  intro k abc cy ok
  refine ⟨fun _ _ => lastThree abc cy ok,?_⟩
  intro i j n h
  by_cases tooLong : 3 < n
  · have pos := (lastThree abc cy ok (part h 0 3 (by omega))).1
    have nxt := (lastThree abc cy ok (part h 1 3 (by omega))).1
    simp at pos nxt
    omega
  omega

end Zodiac.Runs
