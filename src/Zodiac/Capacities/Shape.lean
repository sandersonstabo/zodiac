import Zodiac.Capacities.Counting
import Zodiac.Inventory.Capacity

namespace Zodiac.Capacities

open Rotation Counting Inventory Alphabet

variable {k j : Key Letter} {c d : Char} {g : Word} {q : Profile}

def Equivalent (k j : Key Letter) :=
  ∀ c ∈ z13, ∀ d ∈ z13, k c = k d ↔ j c = j d

theorem own (hc : c ∈ z13) : c ∈ classOf k c :=
  mem_group.mpr ⟨hc,rfl⟩

theorem equalGroup (hc : c ∈ z13) : classOf k c = classOf k d ↔ k c = k d := by
  constructor
  · intro eq
    have e : c ∈ classOf k d := eq ▸ (own (k:=k) hc)
    exact (mem_group.mp e).2
  · intro eq; unfold classOf;rw [eq]

theorem occurs (hg : g ∈ pattern k) : ∃ c ∈ z13, classOf k c = g := by
  obtain ⟨a,hm,rfl⟩ := List.mem_map.mp hg
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hm)
  exact ⟨_,List.mem_eraseDups.mp hc,rfl⟩

theorem uniqueGroups (k : Key Letter) : (pattern k).Nodup := by
  apply ndMap (without_duplicates _)
  intro a ha b _ eq
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp ha)
  have e : c ∈ group k b := by
    change group k (k c) = group k b at eq
    rw [← eq]
    exact own (List.mem_eraseDups.mp hc)
  exact (mem_group.mp e).2

theorem equivalent_of_text (eq : z13.map k = z13.map j) : Equivalent k j := by
  intro c hc d hd
  rw [List.map_inj_left.mp eq c hc,List.map_inj_left.mp eq d hd]

theorem sameGroup (h : Equivalent k j) (hc : c ∈ z13) : classOf k c = classOf j c := by
  unfold classOf project
  apply List.filter_congr
  intro d hd
  simp only [h d (List.mem_eraseDups.mp hd) c hc]

def names (k : Key Letter) (s : Word) := (s.map k).eraseDups.map (group k)

theorem first (k : Key Letter) (c : Char) (s : Word) :
    names k (c::s) = classOf k c :: names k (s.filter fun d => !(k d == k c)) := by
  simp only [names,List.map_cons,List.eraseDups_cons,List.filter_map,Function.comp_def]
  rfl

theorem sameNames (h : Equivalent k j) (s : Word) (sub : s ⊆ z13) : names k s = names j s := by
  match s with
  | [] => rfl
  | c::s =>
    have hc : c ∈ z13 := sub (by simp)
    have hs : s ⊆ z13 := fun x hx => sub (by simp [hx])
    have eq : (s.filter fun d => !(k d == k c)) = (s.filter fun d => !(j d == j c)) := by
      apply List.filter_congr
      intro d hd
      apply congrArg Bool.not
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq,beq_iff_eq,h d (hs hd) c hc]
    rw [first,first,sameGroup h hc,eq]
    have contained : (s.filter fun d => !(j d == j c)) ⊆ z13 :=
      fun _ hx => hs (List.mem_filter.mp hx).1
    rw [sameNames h _ contained]
termination_by s.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem sameShape (h : Equivalent k j) : pattern k = pattern j :=
  sameNames h z13.eraseDups (fun _ hx => List.mem_eraseDups.mp hx)

theorem equalMembership (eq : pattern k = pattern j) (hc : c ∈ z13) :
    classOf k c = classOf j c := by
  have hg : classOf k c ∈ pattern j := eq ▸ group_in k c hc
  obtain ⟨d,_,hd⟩ := occurs hg
  have mem : c ∈ classOf j d := by rw [hd];exact own hc
  rw [← hd]
  exact (equalGroup hc).mpr (mem_group.mp mem).2 |>.symm

theorem copiesSolo (s : Solo k) (h : Equivalent k j) : Solo j := by
  intro a
  by_cases seen : ∃ c ∈ z13, j c = a
  · obtain ⟨c,hc,rfl⟩ := seen
    have eq : project j (j c) z13 = project k (k c) z13 := by
      apply List.filter_congr
      intro d hd
      simp only [h d hd c hc]
    rw [eq]
    exact s _
  · have empty : project j a z13 = [] := by
      simp only [project,List.filter_eq_nil_iff,decide_eq_true_eq]
      exact fun c hc eq => seen ⟨c,hc,eq⟩
    rw [empty]
    exact ⟨[],by simp,0,by simp [copies]⟩

def mode (linked : Bool) (k : Key Letter) := if linked then Extendable k else Solo k

theorem copiesMode {linked : Bool} (s : mode linked k) (h : Equivalent k j) :
    mode linked j := by
  cases linked
  · exact copiesSolo s h
  · obtain ⟨solo,triples⟩ := (extension k).mp s
    have ok := compatible.mpr triples
    rw [sameShape h] at ok
    exact (extension j).mpr ⟨copiesSolo solo h,compatible.mp ok⟩

theorem intersection : Intersection := by
  intro linked w
  constructor
  · rintro ⟨k,ok,h,rfl⟩
    exact ⟨⟨k,ok,fun c hc => (Bool.and_eq_true_iff.mp (h c hc)).1,rfl⟩,
           ⟨k,ok,fun c hc => (Bool.and_eq_true_iff.mp (h c hc)).2,rfl⟩⟩
  · rintro ⟨⟨k,ok,h,rfl⟩,j,_,f,e⟩
    refine ⟨k,ok,?_,rfl⟩
    intro c hc
    apply Bool.and_eq_true_iff.mpr
    refine ⟨h _ hc,?_⟩
    have lateEnough := f _ hc
    rw [sameGroup (equivalent_of_text e) hc,List.map_inj_left.mp e c hc] at lateEnough
    exact lateEnough

end Zodiac.Capacities
