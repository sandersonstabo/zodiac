import Zodiac.Rotation.Groups

namespace Zodiac.Rotation

variable {α : Type} [DecidableEq α] {k : Key α} {a u v w : α}

def spareKey (key : Key α) (u v w : α) : Key α := fun c =>
  if c ∈ z13 then key c else if c = 'C' then u else if c = 'O' then v else w

theorem agreement {k' : Key α} (same : ∀ c ∈ z13, k' c = k c) (letter : α) :
    project k' letter z13 = project k letter z13 := by
  apply List.filter_congr
  intro c hc
  simp [same c hc]

omit [DecidableEq α] in
theorem spare_agrees (key : Key α) (u v w : α) :
    ∀ c ∈ z13, spareKey key u v w c = key c := by
  intro c hc
  simp [spareKey, hc]

def Fresh (key : Key α) (value : α) := value ∉ old.map key

omit [DecidableEq α] in
theorem fresh_iff : Fresh k a ↔ ∀ c ∈ z13, k c ≠ a := by
  simp [Fresh, old]

def cOnly (c : Char) := !(z13.contains c) && c == 'C'
def oOnly (c : Char) := !(z13.contains c) && c != 'C' && c == 'O'
def others (c : Char) := !(z13.contains c) && c != 'C' && c != 'O'

theorem completion_words :
    Common [] (z32.filter cOnly) ∧ Common [] (z32.filter oOnly) ∧ Common [] (z32.filter others) := by
  have use (y : Word) (proof : y.eraseDups.Nodup ∧ List.IsInfix y (copies y.eraseDups 2)) :
      Common [] y := ⟨_, proof.1, ⟨0, [], [], rfl⟩, ⟨2, proof.2⟩⟩
  exact ⟨use _ (by decide +kernel), use _ (by decide +kernel), use _ (by decide +kernel)⟩

theorem fill_fresh (unique : [u,v,w].Nodup) (fresh : Fresh k a) :
    Common (project k a z13) (project (spareKey k u v w) a z32) := by
  have unknown := fresh_iff.mp fresh
  have blank : project k a z13 = [] := by
    apply List.filter_eq_nil_iff.mpr
    exact fun c hc => by simp [unknown c hc]
  rw [blank]
  obtain ⟨cOK, oOK, restOK⟩ := completion_words
  simp at unique
  by_cases ha : a = u
  · subst a
    have proj : project (spareKey k u v w) u z32 = z32.filter cOnly := by
      apply List.filter_congr
      intro c _
      by_cases p : c ∈ z13
      · simp [spareKey, cOnly, p, unknown c p]
      · simp [spareKey, cOnly, p]
        split <;> grind
    exact proj ▸ cOK
  by_cases hb : a = v
  · subst a
    have proj : project (spareKey k u v w) v z32 = z32.filter oOnly := by
      apply List.filter_congr
      intro c _
      by_cases p : c ∈ z13
      · simp [spareKey, oOnly, p, unknown c p]
      · simp [spareKey, oOnly, p]
        split <;> grind
    exact proj ▸ oOK
  by_cases hd : a = w
  · subst a
    have proj : project (spareKey k u v w) w z32 = z32.filter others := by
      apply List.filter_congr
      intro c _
      by_cases p : c ∈ z13
      · simp [spareKey, others, p, unknown c p]
      · simp [spareKey, others, p]
        split <;> grind
    exact proj ▸ restOK
  have empty : project (spareKey k u v w) a z32 = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c _
    simp [spareKey]
    split <;> grind
  rw [empty]
  exact ⟨[], by simp, ⟨0, [], [], rfl⟩, ⟨0, [], [], rfl⟩⟩

theorem fill_all (s : Solo k) (t : ObeysTriples k) (unique : [u,v,w].Nodup)
    (fu : Fresh k u) (fv : Fresh k v) (fw : Fresh k w) :
    Cycling (spareKey k u v w) := by
  intro a
  rw [agreement (spare_agrees k u v w)]
  by_cases fresh : a ∉ old.map k
  · exact fill_fresh unique fresh
  · have seen : a ∈ old.map k := by simpa using fresh
    have hu : u ≠ a := by rintro rfl; exact fu seen
    have hv : v ≠ a := by rintro rfl; exact fv seen
    have hw : w ≠ a := by rintro rfl; exact fw seen
    have proj : project (spareKey k u v w) a z32 = retain (group k a) z32 := by
      apply List.filter_congr
      intro c _
      by_cases p : c ∈ z13
      · simp [spareKey, p, mem_group]
      · simp [spareKey, p, mem_group]
        split <;> grind
    rw [proj]
    exact common_old s t a

theorem necessary (h : Extendable k) : Solo k ∧ ObeysTriples k := by
  obtain ⟨other, same, valid⟩ := h
  constructor
  · intro a
    obtain ⟨cycle, unique, part, _⟩ := valid a
    rw [← agreement same]
    exact ⟨cycle, unique, part⟩
  · have triple := twoExclusions other valid
    rw [same 'N' (by decide +kernel), same '[' (by decide +kernel),
        same 'M' (by decide +kernel), same 'z' (by decide +kernel)] at triple
    exact triple

omit [DecidableEq α] in
theorem split_length (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter fun a => !(p a)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : p a <;> simp [h] <;> omega

theorem three_spare {pool : List α} (unique : pool.Nodup) (size : 11 ≤ pool.length) (k : Key α) :
    ∃ u v w, [u,v,w].Nodup ∧ Fresh k u ∧ Fresh k v ∧ Fresh k w := by
  let p := fun a => (old.map k).contains a
  let remaining := pool.filter fun a => !p a
  have included : pool.filter p ⊆ old.map k := by
    intro b hb
    simpa [p] using (List.mem_filter.mp hb).2
  have bound := (unique.sublist List.filter_sublist).length_le_of_subset included
  rw [List.length_map, show old.length = 8 from by decide +kernel] at bound
  have count : 3 ≤ remaining.length := by
    have n := split_length pool p
    unfold remaining
    omega
  have nodup : remaining.Nodup := unique.sublist List.filter_sublist
  have fresh : ∀ a ∈ remaining, Fresh k a := by
    intro a ha
    simpa [p, Fresh] using (List.mem_filter.mp ha).2
  match remaining with
  | [] | [_] | [_,_] => simp at count
  | u :: v :: w :: _ =>
    refine ⟨u, v, w, ?_, fresh u (by simp), fresh v (by simp), fresh w (by simp)⟩
    simp at nodup ⊢
    grind

theorem extends_over {pool : List α} (unique : pool.Nodup) (size : 11 ≤ pool.length) :
    Extendable k ↔ Solo k ∧ ObeysTriples k := by
  constructor
  · exact necessary
  · rintro ⟨s, t⟩
    obtain ⟨u, v, w, ha, hu, hv, hw⟩ := three_spare unique size k
    exact ⟨spareKey k u v w, spare_agrees k u v w, fill_all s t ha hu hv hw⟩

theorem extension : ExtensionCriterion := by
  intro k
  exact extends_over (List.nodup_finRange 26) (by simp)

end Zodiac.Rotation
