import Zodiac.Panel.Check

namespace Zodiac.Panel

open Rotation Covering Catalog Clues Partial Multiplicity

variable {k : Key Char} {r : Rule}

theorem avoiding (member : r ∈ table) (eq : r.1 = (0,0)) (upper : Upper k inner) :
    Fits k r.2 ↔ Avoids k := by
  constructor
  · intro ok s hs bad
    have sub : "AN0M".toList ⊆ inner := by decide +kernel
    have test := (inside member ok).2 s (sub hs)
    simp only [allowed,eq,↓reduceIte,List.contains_iff_mem.mpr hs,List.contains_iff_mem.mpr bad] at test
    contradiction
  intro avoids
  apply fits member upper
  intro s _
  by_cases hs : s ∈ "AN0M".toList
  · simp [allowed,eq,avoids s hs]
  simp at hs
  simp [allowed,eq,hs]

theorem necessary (member : r ∈ table) (neq : r.1 ≠ (0,0)) (valid : Works k r.1) :
    Fits k r.2 := by
  obtain ⟨good,support,_⟩ := ready valid
  apply fits member good.1
  intro s hs
  simp only [allowed,ite_eq_right neq,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,
    bne_iff_ne,beq_iff_eq,Bool.not_eq_true',accepts_iff]
  constructor
  · rintro ⟨i,a⟩ hi
    by_cases same : i = s
    · subst i
      exact .inr (support.1 (s,a) hi hs).symm
    exact .inl same
  by_cases use : k s ∈ units
  · obtain ⟨c,hc,sub⟩ := support.2 _ use
    right
    refine ⟨c,hc,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|h
    · exact sub (List.mem_append_left _ (group_iff.mpr ⟨hs,rfl⟩))
    exact sub (List.mem_append_right _ h)
  left
  simpa using use

theorem precise (member : r ∈ table) (neq : r.1 ≠ (0,0)) (h : Fits k r.2) :
    Agrees k (pins r.1) := by
  rintro ⟨s,a⟩ hs hi
  have test := (inside member h).2 s hi
  simp only [allowed,ite_eq_right neq,Bool.and_eq_true] at test
  have eq := List.all_eq_true.mp test.1 (s,a) hs
  exact (show a = k s by simpa using eq).symm

theorem sufficientAt (member : r ∈ table) (neq : r.1 ≠ (0,0)) (h : Fits k r.2)
    (valid : Distinct k) : Works k r.1 := by
  have used := (coverage.2.1 _ member).resolve_left neq
  have agree := precise member neq h
  have good : Sound k := ⟨(inside member h).1,(localRules k).mpr valid⟩
  apply extend (readyBasis _ used) good
  refine ⟨agree,?_⟩
  intro a ha
  have test := List.all_eq_true.mp sufficientRows r (List.mem_filter.mpr ⟨member,by simpa using neq⟩)
  obtain ⟨c,hc,sub⟩ := good.2 a
  have can := List.all_eq_true.mp (List.all_eq_true.mp test a ha) (bits c)
    (List.mem_map_of_mem (f := bits) hc)
  have accept : accepts (bits (retain (signsOf r.2 a) c ++ fiber (privatePins (pins r.1)) a)) = true := by
    rw [appendBits,filterBits]
    exact can
  obtain ⟨d,hd,fit⟩ := accepts_iff.mp accept
  have admits (s : Char) (hs : s ∈ Covering.group k a) : s ∈ d := by
    obtain ⟨mem,eq⟩ := group_iff.mp hs
    have here : s ∈ signsOf r.2 a := List.mem_filter.mpr ⟨mem,List.contains_iff_mem.mpr (eq ▸ h s mem)⟩
    exact fit (List.mem_append_left _ (keep.mpr ⟨sub hs,here⟩))
  refine ⟨d,hd,?_⟩
  intro s hs
  rcases List.mem_append.mp hs with g|f
  · exact admits s g
  have has := fiber_iff.mp f
  by_cases seen : s ∈ inner
  · exact admits s (group_iff.mpr ⟨seen,agree (s,a) has seen⟩)
  exact fit (List.mem_append_right _ (fiber_iff.mpr (List.mem_filter.mpr ⟨has,by simpa using seen⟩)))

theorem filtering : Filtering := by
  intro k
  constructor
  · intro possible
    obtain ⟨p,hp,ok⟩ := complete.2.2.2.2 k possible
    have good := (ready ok).1
    refine ⟨(localRules k).mp good.2,?_⟩
    have common : p ∈ core → ∃ r ∈ table, Fits k r.2 := by
      intro mem
      obtain ⟨r,hr,eq⟩ := coverage.2.2
      exact ⟨r,hr,(avoiding hr eq good.1).mpr (quiet (ready ok).2.1 (clearCore _ mem))⟩
    rcases coverage.1 p hp with hc|⟨r,hr,rfl⟩
    · exact common hc
    have neq : ∀ q ∈ basis, q ≠ (0,0) := by decide +kernel
    exact ⟨r,hr,necessary hr (neq _ hp) ok⟩
  rintro ⟨good,r,mem,h⟩
  by_cases eq : r.1 = (0,0)
  · have upper := (inside mem h).1
    obtain ⟨p,_,hp,ok⟩ := placeQuiet ⟨upper,(localRules k).mpr good⟩ ((avoiding mem eq upper).mp h)
    exact ⟨p,complete.2.2.2.1 hp,ok⟩
  exact ⟨_,complete.2.2.2.1 ((coverage.2.1 _ mem).resolve_left eq),sufficientAt mem eq h good⟩

end Zodiac.Panel
