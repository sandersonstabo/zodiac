import Zodiac.Partial.Extend

namespace Zodiac.Partial

open Rotation Clues

theorem criterion : Criterion := by
  intro m unique covered size
  constructor
  · rintro ⟨k,good,agree,_⟩ a
    exact reduce good a (fiber m a) (fun c h => agree (c,a) (fiber_iff.mp h))
  intro good
  obtain ⟨u,v,w,d,p,q,r⟩ := spares m size
  refine ⟨fill m u v w,?_,marked unique,?_⟩
  · intro a
    by_cases present : a ∈ values m
    · rw [old unique p q r present,old unique p q r present]
      exact good a
    rw [unseen unique covered present,unseen unique covered present]
    have empty : z13.filter (fun c => !(z13.contains c) && decide (fallback u v w c = a)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro c hc
      simp [hc]
    rw [empty]
    exact filter_common (spare m) (residual d a)
  · intro c absent
    rw [unused absent]
    unfold fallback
    split
    · exact p.1
    split
    · exact q.1
    · exact r.1

end Zodiac.Partial
