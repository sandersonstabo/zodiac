import Zodiac.Diagnosis.Attained

namespace Zodiac.Diagnosis

open Rotation Controls Overlap

set_option maxRecDepth 32768
set_option maxHeartbeats 108000000
set_option synthInstance.maxSize 2048

variable {α : Type} [DecidableEq α] {k : Key α} {u v w x y z : Word} {i j n : Nat} {a b c : Char}

theorem permDouble (h : v.Perm [a,a]) : v = [a,a] := by
  cases v with
  | nil => have e := h.length_eq; simp at e
  | cons c r =>
    have eq : c = a := by simpa using h.subset (by simp : c ∈ c::r)
    subst c
    rw [(List.perm_cons a).mp h |>.eq_singleton]

theorem fourth (e : y.Perm (window .printed 178)) :
    ¬ joint (sample .printed 52) y (decode .printed) := by
  have q : retain ['M','^'] (window .printed 178) = ['M','M'] := by decide +kernel
  have t : (retain ['M','^'] y).Perm (retain ['M','^'] (window .printed 178)) := e.filter _
  rw [q] at t
  intro g
  apply collision (a:='M') (b:='^') g
  refine ⟨by decide,by decide +kernel,List.mem_append_left _ (by decide +kernel),?_⟩
  rw [permDouble t]
  decide +kernel

theorem small (d : Code) : ∀ p ∈ locations d, 8 < (sample d p.1).eraseDups.length := by
  cases d <;> decide +kernel

theorem reverse (d : Code) (s : selected d i j) (h : excision (window d j) z)
    (g : y.Perm z) (v : joint (sample d i) y (decode d)) : loose d i j = true := by
  by_cases l : loose d i j = true
  · exact l
  have m := (intact h).trans g.symm.subset
  exact False.elim (robust.2.2.2 d i j s (by simpa using l) y m (decode d) ⟨rfl,rfl⟩ v)

theorem classification : Exact := by
  intro d i j s
  have mem : (i,j) ∈ locations d := found d ▸ (listPair d i j).mpr s
  refine ⟨small d _ mem,⟨?_,?_⟩,⟨?_,attained d i j s⟩⟩
  · rintro ⟨y,g,h⟩
    have a := reverse d s (.inl rfl) g h
    simp [loose] at a
    rcases a with ⟨⟨⟨p,q⟩,t⟩,u⟩|⟨⟨rfl,rfl⟩,rfl⟩
    · exact ⟨p,q,t,u⟩
    exact False.elim (fourth g h)
  · rintro ⟨rfl,rfl,p,q⟩
    have yes : loose .first 112 j = true := by simp [loose,p,q]
    obtain ⟨_,g,h⟩ := examples .first _ mem yes
    exact ⟨_,g,solved h⟩
  rintro ⟨z,h,y,p,q⟩
  exact reverse d s h p q

end Zodiac.Diagnosis
