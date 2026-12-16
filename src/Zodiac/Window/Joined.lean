import Zodiac.Window.Marks

namespace Zodiac.Window

open Rotation Runs Counting

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {x v : Word}

variable {a o n : Char}

def arrangements (extend : Bool) (k : Key Char) (p : SizeProfile) (o n : Char) :=
  ∃ g, finiteCover [k 'A',o,n] g k p extend ∧
    'C' ∈ g (k 'A') ∧ 'O' ∈ g o ∧ '9' ∈ g n

theorem joined (s : simple k) (opt : option p k true o) (low : 3 ≤ p (k 'A'))
    (high : p (k 'A') ≤ 7) : arrangements extend k p o (k 'A') := by
  let g := fun c => if c = k 'A' then mainRing true (p (k 'A')) else attach p k true o
  have off := (prefixFree opt.2.1).1
  have ac : g (k 'A') = mainRing true (p (k 'A')) := ite_eq_left rfl
  have oo : g o = attach p k true o := ite_eq_right off
  obtain ⟨h,away',c,nine⟩ := markFirst (p := p) s extend true (by omega) high low
  obtain ⟨j,other,r⟩ := markSide s opt extend
  refine ⟨g,⟨?_,?_⟩,ac.symm ▸ c,oo.symm ▸ r,ac.symm ▸ nine rfl⟩
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl <;> first | rw [ac]; exact h | rw [oo]; exact j
  intro a ha b hb d outside inside yes
  have disjoint (u : d ∈ g (k 'A')) (v : d ∈ g o) : False := by
    rw [ac] at u
    rw [oo] at v
    exact (apart true).1 _ (away' d u outside) (other d v outside)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
  grind only

theorem unjoined (s : simple k) (opt : option p k true o) (alt : option p k false n)
    (ne : o ≠ n) (low : 2 ≤ p (k 'A')) (hi : p (k 'A') ≤ 4) :
    arrangements extend k p o n := by
  let g := fun c => if c = k 'A' then mainRing false (p (k 'A')) else
    if c = o then attach p k true o else attach p k false n
  have off := (prefixFree opt.2.1).1
  have gap := (prefixFree alt.2.1).1
  have ac : g (k 'A') = mainRing false (p (k 'A')) := ite_eq_left rfl
  have oo : g o = attach p k true o := by simp [g,off]
  have nn : g n = attach p k false n := by simp [g,gap,Ne.symm ne]
  obtain ⟨h,away',c,_⟩ := markFirst (p := p) s extend false low (by omega) hi
  obtain ⟨j,other,r⟩ := markSide s opt extend
  obtain ⟨m,last,t⟩ := markSide s alt extend
  refine ⟨g,⟨?_,?_⟩,ac.symm ▸ c,oo.symm ▸ r,nn.symm ▸ t⟩
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl <;> first | rw [ac]; exact h | rw [oo]; exact j | rw [nn]; exact m
  intro a ha b hb d outside inside yes
  have one (u : d ∈ g (k 'A')) (v : d ∈ g o) : False := by
    rw [ac] at u
    rw [oo] at v
    exact (apart false).1 _ (away' d u outside) (other d v outside)
  have two (u : d ∈ g (k 'A')) (v : d ∈ g n) : False := by
    rw [ac] at u
    rw [nn] at v
    exact (apart false).2.1 _ (away' d u outside) (last d v outside)
  have three (u : d ∈ g o) (v : d ∈ g n) : False := by
    rw [oo] at u
    rw [nn] at v
    exact (apart false).2.2 _ (other d u outside) (last d v outside)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
  grind only

end Zodiac.Window
