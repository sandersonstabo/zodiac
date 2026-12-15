import Zodiac.Counting.Size

namespace Zodiac.Counting

open Rotation

def Draw (s : Word) (P : Key Char → Prop) (w : Word) :=
  ∃ g, P g ∧ s.map g = w

def Grid (s : Word) (A : Char → Word) (g : Key Char) := ∀ a ∈ s, g a ∈ A a

variable {s t : Word} {n : Nat} {P : Key Char → Prop} {A : Char → Word}

theorem exchange (h : Size (Draw s P) n)
    (same : ∀ g, P g → ∀ k, P k → (s.map g = s.map k ↔ t.map g = t.map k)) :
    Size (Draw t P) n := by
  classical
  let lift (w : Word) : Key Char := if a : Draw s P w then a.choose else id
  have used (w : Word) (a : Draw s P w) : P (lift w) ∧ s.map (lift w) = w := by
    simpa [lift,a] using a.choose_spec
  have out := h.image (fun w => t.map (lift w)) (by
    intro a ha b hb eq
    obtain ⟨validA,ea⟩ := used _ ha
    obtain ⟨validB,eb⟩ := used _ hb
    exact ea.symm.trans (((same _ validA _ validB).mpr eq).trans eb))
  apply out.transport
  intro w
  constructor
  · rintro ⟨v,op,eq⟩
    exact ⟨_,(used _ op).1,eq⟩
  · rintro ⟨g,hg,rfl⟩
    have yes : Draw s P (s.map g) := ⟨g,hg,rfl⟩
    exact ⟨_,yes,(same _ (used _ yes).1 g hg).mp (used _ yes).2⟩

theorem splitGrid {x : Char} (no : x ∉ s) (w : Word) :
    Draw (x :: s) (Grid (x :: s) A) w ↔
      ∃ l ∈ A x, ∃ v, Draw s (Grid s A) v ∧ l :: v = w := by
  constructor
  · rintro ⟨g,h,rfl⟩
    exact ⟨g x,h x (by simp),s.map g,⟨g,fun a ha => h a (by simp [ha]),rfl⟩,rfl⟩
  · rintro ⟨l,hl,_,⟨g,h,rfl⟩,rfl⟩
    let k : Key Char := fun a => if a = x then l else g a
    have same (a : Char) (ha : a ∈ s) : k a = g a := by
      have ne : a ≠ x := fun eq => no (eq ▸ ha)
      simp [k,ne]
    have first : k x = l := by simp [k]
    refine ⟨k,?_,by rw [List.map_cons,first,List.map_congr_left same]⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|t
    · rwa [first]
    · rw [same a t]
      exact h a t

theorem grid (nd : s.Nodup) (unique : ∀ a ∈ s, (A a).Nodup) :
    Size (Draw s (Grid s A)) ((s.map fun a => (A a).length).prod) := by
  induction s with
  | nil =>
    rw [List.map_nil,List.prod_nil]
    apply (Size.single ([] : Word)).transport
    intro w
    constructor
    · rintro rfl
      exact ⟨id,by simp [Grid],rfl⟩
    · rintro ⟨g,_,rfl⟩
      rfl
  | cons c s ih =>
    obtain ⟨no,ns⟩ := List.nodup_cons.mp nd
    have h := ih ns (fun a ha => unique a (by simp [ha]))
    have n := unique c (by simp)
    rw [List.map_cons,List.prod_cons]
    have added := Size.constant n (fun l w => ∃ v, Draw s (Grid s A) v ∧ l :: v = w)
      (fun l _ => h.image (l :: ·) (by intro a _ b _ eq;exact (List.cons.inj eq).2)) (by
        rintro a _ b _ _ ⟨v,_,rfl⟩ ⟨u,_,e⟩
        exact (List.cons.inj e).1.symm)
    exact added.transport (fun w => (splitGrid no w).symm)

end Zodiac.Counting
