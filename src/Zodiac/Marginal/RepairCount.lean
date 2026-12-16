import Zodiac.Marginal.Candidates

namespace Zodiac.Marginal

open Rotation Counting Distance

theorem shortForm {u : Word} (h : validTriple u) :
    ∃ x e hook, u = [x,e,hook] := by
  have eq := h.2.2
  match u with
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at eq
  | [x,e,hook] => exact ⟨x,e,hook,rfl⟩

theorem fillingCount : Size validTriple 7980 := by
  have card : Size (Draw ['X','E','H'] (injects ['X','E','H'] pool)) 7980 := by
    exact labelings ['X','E','H'] pool (by decide +kernel) (by decide +kernel)
  apply card.transport
  intro u
  constructor
  · rintro ⟨j,h,rfl⟩
    refine ⟨?_,ndMap (by decide +kernel) h.2,by simp⟩
    intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact h.1 a ha
  · intro h
    obtain ⟨x,e,k,rfl⟩ := shortForm h
    let f : Key Char := fun c => if c = 'X' then x else if c = 'E' then e else k
    refine ⟨f,⟨?_,?_⟩,rfl⟩
    · have sub := h.1
      intro c hc
      rcases List.mem_cons.mp hc with rfl|hc
      · exact sub (.head _)
      rcases List.mem_cons.mp hc with rfl|hc
      · exact sub (.tail _ (.head _))
      rw [List.mem_singleton.mp hc]
      exact sub (.tail _ (.tail _ (.head _)))
    · have nd := h.2.1
      intro a ha b hb eq
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false] at ha hb nd
      rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> simp [f] at eq <;> grind

theorem sideCount (f : Bool) :
    Size (fun w => ∃ u, validTriple u ∧ spelled f u = w) 7980 := by
  apply fillingCount.image
  intro a ha b hb eq
  obtain ⟨x,e,h,rfl⟩ := shortForm ha
  obtain ⟨y,j,k,rfl⟩ := shortForm hb
  have same := blockParameterization.2.2 (changed f x e h) (changed f y j k) eq
  cases f <;> simp [changed] at same <;> grind

theorem countRepairs : CountRepairs := by
  have disj : ∀ w, (∃ u, validTriple u ∧ spelled true u = w) →
      (∃ v, validTriple v ∧ spelled false v = w) → False := by
    rintro w ⟨u,hu,rfl⟩ ⟨v,hv,eq⟩
    obtain ⟨x,e,h,rfl⟩ := shortForm hu
    obtain ⟨y,j,k,rfl⟩ := shortForm hv
    have same := blockParameterization.2.2 (changed false y j k) (changed true x e h) eq
    have hx : x ∈ pool := hu.1 (.head _)
    have no : 'N' ∉ pool := by decide +kernel
    have a : 'N' = x := congrArg (fun p => p.left.a) same
    exact no (a.symm ▸ hx)
  apply ((sideCount true).union (sideCount false) disj).transport
  intro w
  constructor
  · rintro (⟨u,h,rfl⟩|⟨u,h,rfl⟩)
    · obtain ⟨x,e,k,rfl⟩ := shortForm h
      exact ⟨changed true x e k,(changedIff ..).mpr h,rfl⟩
    · obtain ⟨x,e,k,rfl⟩ := shortForm h
      exact ⟨changed false x e k,(changedIff ..).mpr h,rfl⟩
  · rintro ⟨v,ok,rfl⟩
    obtain ⟨f,x,e,h,good,rfl⟩ := (exactRepairs v).mp ok
    cases f
    · exact Or.inr ⟨[x,e,h],good,rfl⟩
    · exact Or.inl ⟨[x,e,h],good,rfl⟩

end Zodiac.Marginal
