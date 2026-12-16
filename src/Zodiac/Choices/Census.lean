import Zodiac.Choices.Family

namespace Zodiac.Choices

open Covering Counting

abbrev Bundle := List (List Spot)

def draw : Bundle → List Spot → Prop
  | [], ps => ps = []
  | g :: gs, ps => ∃ x ∈ g, ∃ ys, draw gs ys ∧ x :: ys = ps

def count (gs : Bundle) := (gs.map List.length).prod

def members (ps : List Spot) := fun q => q ∈ ps

variable {gs : Bundle} {ps qs : List Spot}

theorem number (nd : gs.flatten.Nodup) : Size (draw gs) (count gs) := by
  induction gs with
  | nil =>
    exact (Size.single ([] : List Spot)).transport fun p => by simp [draw,eq_comm]
  | cons g gs ih =>
    rw [List.flatten_cons,List.nodup_append] at nd
    have tail := ih nd.2.1
    have combined := Size.constant nd.1
      (fun x ps => ∃ ys, draw gs ys ∧ x :: ys = ps)
      (fun x _ => tail.image (x :: ·) (by intro a _ b _ h; exact (List.cons.inj h).2)) (by
        rintro a _ b _ _ ⟨s,_,rfl⟩ ⟨t,_,eq⟩
        exact (List.cons.inj eq).1.symm)
    unfold count
    rw [List.map_cons,List.prod_cons]
    exact combined.transport fun p => by rw [draw]

theorem assembled (h : draw gs ps) :
    ps.length = gs.length ∧ ps ⊆ gs.flatten ∧ Hits gs ps ∧ (gs.flatten.Nodup → ps.Nodup) := by
  induction gs generalizing ps with
  | nil =>
    rw [draw] at h
    simp [h,Hits]
  | cons g gs ih =>
    rw [draw] at h
    obtain ⟨x,hx,t,ht,rfl⟩ := h
    obtain ⟨len,sub,all,clean⟩ := ih ht
    rw [List.flatten_cons]
    refine ⟨by simp [len],?_,?_,?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|tv
      · exact List.mem_append_left _ hx
      exact List.mem_append_right _ (sub tv)
    · intro row hr
      rcases List.mem_cons.mp hr with rfl|tail
      · exact ⟨_,hx,by simp⟩
      obtain ⟨q,hq,found⟩ := all _ tail
      exact ⟨q,hq,List.mem_cons_of_mem _ found⟩
    intro nd
    obtain ⟨_,nt,apart⟩ := List.nodup_append.mp nd
    exact List.nodup_cons.mpr ⟨fun h => apart x hx x (sub h) rfl,clean nt⟩

theorem unambiguous (nd : gs.flatten.Nodup) (left : draw gs ps) (right : draw gs qs)
    (equal : members ps = members qs) : ps = qs := by
  induction gs generalizing ps qs with
  | nil => rw [draw] at left right; exact left.trans right.symm
  | cons g gs ih =>
    rw [draw] at left right
    obtain ⟨x,hx,tail,ht,rfl⟩ := left
    obtain ⟨y,hy,rest,hr,rfl⟩ := right
    rw [List.flatten_cons,List.nodup_append] at nd
    have unique : x ∈ y :: rest := by
      have h : members (x::tail) x := by simp [members]
      rw [equal] at h
      exact h
    have xy : x = y := (List.mem_cons.mp unique).resolve_right fun h =>
      nd.2.2 x hx x ((assembled hr).2.1 h) rfl
    subst y
    have e : members tail = members rest := by
      funext i
      by_cases eq : i = x
      · subst i
        have a : x ∉ tail := fun h => nd.2.2 x hx x ((assembled ht).2.1 h) rfl
        have b : x ∉ rest := fun h => nd.2.2 x hx x ((assembled hr).2.1 h) rfl
        simp [members,a,b]
      simpa [members,eq] using congrFun equal i
    exact congrArg (x :: ·) (ih nd.2.1 ht hr e)

theorem choose (h : Hits gs ps) : ∃ qs, draw gs qs ∧ qs ⊆ ps := by
  induction gs with
  | nil => exact ⟨[],by rw [draw],by simp⟩
  | cons g gs ih =>
    obtain ⟨x,hx,mem⟩ := h g (by simp)
    obtain ⟨ys,ok,sub⟩ := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    refine ⟨x :: ys,by rw [draw]; exact ⟨x,hx,ys,ok,rfl⟩,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|inside
    · exact mem
    exact sub inside

theorem census : Census := by
  have sizes : count groups = 172800 := by decide +kernel
  have ways := (number distinct.1).image members (fun _ h _ k => unambiguous distinct.1 h k)
  rw [sizes] at ways
  apply ways.transport
  intro f
  constructor
  · rintro ⟨ps,ok,rfl⟩
    obtain ⟨len,sub,hit,_⟩ := assembled ok
    exact ⟨ps,len.trans distinct.2.1,sufficesFor (sub.trans distinct.2.2) hit,rfl⟩
  rintro ⟨ps,len,valid,rfl⟩
  obtain ⟨qs,drawn,sub⟩ := choose (forced valid len)
  obtain ⟨size,_,_,clean⟩ := assembled drawn
  refine ⟨qs,drawn,?_⟩
  funext p
  apply propext
  refine ⟨fun h => sub h,?_⟩
  intro hp
  change p ∈ qs
  apply Classical.byContradiction
  intro absent
  have nd := List.nodup_cons.mpr ⟨absent,clean distinct.1⟩
  have upper : p :: qs ⊆ ps := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|old
    · exact hp
    exact sub old
  have impossible := nd.length_le_of_subset upper
  rw [List.length_cons,size,distinct.2.1,len] at impossible
  omega

end Zodiac.Choices
