import Zodiac.Turns.Three

namespace Zodiac.Turns

open Rotation Partial Clues Covering Counting

abbrev Entry := Char × Char × Spot

def valid (P : Char → Char → Spot → Prop) (e : Entry) :=
  e.1 ∈ alphabet ∧ e.2.1 ∈ alphabet ∧ P e.1 e.2.1 e.2.2

def Sizes : Prop :=
  Size (valid few) 321 ∧ Size (valid rare) 155 ∧
  Size (fun q : Char × Char => q.1 ∈ alphabet ∧ q.2 ∈ alphabet ∧ ∃ p, rare q.1 q.2 p) 22 ∧
  ∀ p, few 'I' 'R' p ↔ p.1 = 24 ∧ p.2 ∈ [11,12,15,16,17,18]

def allEntries : List Entry :=
  (alphabet.flatMap fun x => [15,16,17,18,19,20,21,22,23].map fun i => (x,'I',5,i)) ++
  (alphabet.flatMap fun y => [11,12,15,16,17,18].map fun i => ('I',y,24,i))

instance (x y : Char) (p : Spot) : Decidable (earlier x y p) := by unfold earlier; infer_instance
instance (x y : Char) (p : Spot) : Decidable (later x y p) := by unfold later; infer_instance
instance (x y : Char) (p : Spot) : Decidable (best x y p) := by unfold best; infer_instance

def four := allEntries.filter fun e => decide (earlier e.1 e.2.1 e.2.2 ∨ later e.1 e.2.1 e.2.2)

def optimal := allEntries.filter fun e => decide (best e.1 e.2.1 e.2.2)

def optPairs := (alphabet.filter fun x => decide (x ∉ ['A','M','N','O'])).map fun x => (x,'I')

set_option maxRecDepth 8192
set_option maxHeartbeats 24000000

theorem fields (e : Entry) : e ∈ allEntries → e.1 ∈ alphabet ∧ e.2.1 ∈ alphabet := by
  have inI : 'I' ∈ alphabet := by decide +kernel
  intro h
  rcases List.mem_append.mp h with left | right
  · obtain ⟨x,hx,t⟩ := List.mem_flatMap.mp left
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp t
    exact ⟨hx,inI⟩
  obtain ⟨y,hy,t⟩ := List.mem_flatMap.mp right
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp t
  exact ⟨inI,hy⟩

theorem listed {x y : Char} {p : Spot} (hx : x ∈ alphabet) (hy : y ∈ alphabet)
    (h : earlier x y p ∨ later x y p) : (x,y,p) ∈ allEntries := by
  rcases p with ⟨r,i⟩
  apply List.mem_append.mpr
  rcases h with ⟨rfl,rfl,_,good⟩ | ⟨rfl,rfl,_,_,good⟩
  · left
    refine List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨i,?_,rfl⟩⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at good ⊢
    grind
  exact Or.inr (List.mem_flatMap.mpr ⟨y,hy,List.mem_map.mpr ⟨i,good,rfl⟩⟩)

theorem sizes : Sizes := by
  have nd : allEntries.Nodup := by decide +kernel
  refine ⟨⟨four,nd.filter _,by decide +kernel,?_⟩,⟨optimal,nd.filter _,by decide +kernel,?_⟩,
    ⟨optPairs,by decide +kernel,by decide +kernel,?_⟩,?_⟩
  · rintro ⟨x,y,p⟩
    simp only [four,List.mem_filter,decide_eq_true_eq,valid]
    constructor
    · rintro ⟨h,ok⟩
      obtain ⟨a,b⟩ := fields _ h
      exact ⟨a,b,(spots x a y b p).mpr ok⟩
    rintro ⟨a,b,t⟩
    have m := (spots x a y b p).mp t
    exact ⟨listed a b m,m⟩
  · rintro ⟨x,y,p⟩
    simp only [optimal,List.mem_filter,decide_eq_true_eq,valid]
    constructor
    · rintro ⟨h,ok⟩
      obtain ⟨a,b⟩ := fields _ h
      exact ⟨a,b,(threeSkips x a y b p).mpr ok⟩
    rintro ⟨a,b,t⟩
    have m := (threeSkips x a y b p).mp t
    exact ⟨listed a b (Or.inl m.1),m⟩
  · rintro ⟨x,y⟩
    have hy : 'I' ∈ alphabet := by decide +kernel
    constructor
    · intro h
      obtain ⟨a,ha,eq⟩ := List.mem_map.mp h
      obtain ⟨hx,no⟩ := List.mem_filter.mp ha
      have nt := of_decide_eq_true no
      cases eq
      refine ⟨hx,hy,(5,15),(threeSkips _ hx _ hy _).mpr ⟨⟨rfl,rfl,?_,Or.inl (by decide +kernel)⟩,?_,?_⟩⟩
      · exact fun e => nt (by simp [e])
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at nt ⊢
        grind
      simp
    rintro ⟨a,b,p,t⟩
    obtain ⟨⟨_,rfl,noO,_⟩,rest,_⟩ := (threeSkips _ a _ b _).mp t
    exact List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨a,decide_eq_true (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at rest ⊢
      grind)⟩,rfl⟩
  intro p
  rw [spots _ (by decide +kernel) _ (by decide +kernel)]
  simp [earlier,later]

end Zodiac.Turns
