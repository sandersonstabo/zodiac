import Zodiac.Capacities.Statements
import Zodiac.Counting.Size

namespace Zodiac.Capacities

open Rotation Counting Inventory

def before (g h : Word) : Bool :=
  closed h || (!closed g && decide (g.length ≤ h.length))

def uniformRemoval : Profile → Bool
  | .free | .excluding _ => true
  | _ => false

def inside (q : Profile) (g h : Word) : Bool :=
  uniformRemoval q || (if closed g then g.length == h.length else decide (g.length ≤ h.length))

def domain (q : Profile) (g : Word) :=
  (List.finRange 26).filter (accepts q g)

theorem mem (q : Profile) (g : Word) (a : Letter) : a ∈ domain q g ↔ accepts q g a = true := by
  simp [domain]

theorem nd (q : Profile) (g : Word) : (domain q g).Nodup := by
  exact List.filter_sublist.nodup (List.nodup_finRange _)

theorem nested {q : Profile} {g h : Word} {a : Letter}
    (ord : before g h = true) (ha : a ∈ domain q h) :
    a ∈ domain q g ↔ inside q g h = true := by
  rw [mem] at ha ⊢
  unfold before at ord
  cases q <;> simp [accepts,inside,fits,uniformRemoval] at ha ⊢ <;> grind

def insertGroup (x : Word) : Pattern → Pattern
  | [] => [x]
  | y::ys => if before x y then x::y::ys else y::insertGroup x ys

def arrange : Pattern → Pattern
  | [] => []
  | x::xs => insertGroup x (arrange xs)

theorem inserted (x : Word) (p : Pattern) : (insertGroup x p).Perm (x::p) := by
  induction p with
  | nil => exact .refl _
  | cons y p ih =>
    rw [insertGroup]
    split
    · exact .refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap _ _ _)

theorem permuted (p : Pattern) : (arrange p).Perm p := by
  induction p with
  | nil => exact .refl _
  | cons x p ih => exact (inserted x _).trans (.cons _ ih)

theorem insertedOrder (x : Word) (p : Pattern) (ord : p.Pairwise (fun g h => before g h = true)) :
    (insertGroup x p).Pairwise (fun g h => before g h = true) := by
  induction p with
  | nil => simp [insertGroup]
  | cons y p ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ord
    rw [insertGroup]
    split
    next le =>
      refine List.pairwise_cons.mpr ⟨?_,ord⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|inP
      · exact le
      · have h := first a inP
        unfold before at *
        grind
    next gt =>
      refine List.pairwise_cons.mpr ⟨?_,ih rest⟩
      intro a ha
      rcases List.mem_cons.mp ((inserted x p).mem_iff.mp ha) with rfl|inP
      · unfold before at *
        grind
      · exact first a inP

theorem ordered (p : Pattern) : (arrange p).Pairwise (fun g h => before g h = true) := by
  induction p with
  | nil => exact .nil
  | cons x p ih => exact insertedOrder x _ ih

def Good (q : Profile) (p : Pattern) (f : Assignment) :=
  (∀ g ∈ p, f g ∈ domain q g) ∧
  (∀ g ∈ p, ∀ h ∈ p, f g = f h → g = h) ∧
  (∀ g, g ∉ p → f g = 0)

theorem canonical (q : Profile) (p : Pattern) (f : Assignment) :
    Good q (arrange p) f ↔ Good q p f := by
  simp only [Good,(permuted p).mem_iff]

def available (q : Profile) (p : Pattern) (g : Word) (f : Assignment) (a : Letter) :=
  a ∈ domain q g ∧ ∀ h ∈ p, f h ≠ a

theorem leftOver {q : Profile} {p : Pattern} {g : Word} {f : Assignment}
    (unique : p.Nodup) (ord : ∀ h ∈ p, before g h = true) (hf : Good q p f) :
    Size (available q p g f) ((domain q g).length - p.countP (inside q g)) := by
  let pre := p.filter (inside q g)
  have all : Size (fun a => a ∈ domain q g) (domain q g).length :=
    ⟨_,nd _ _,rfl,fun _ => Iff.rfl⟩
  have other : Size (fun h => h ∈ pre) (p.countP (inside q g)) :=
    ⟨pre,List.filter_sublist.nodup unique,List.countP_eq_length_filter.symm,fun _ => Iff.rfl⟩
  have sub : pre ⊆ p := fun _ hx => (List.mem_filter.mp hx).1
  have used := other.image f (fun h hh i hi => hf.2.1 h (sub hh) i (sub hi))
  have taken := all.diff used (by
    rintro _ ⟨h,hh,rfl⟩
    exact (nested (ord h (sub hh)) (hf.1 h (sub hh))).mpr (List.mem_filter.mp hh).2)
  apply taken.transport
  intro a
  unfold available
  refine and_congr_right fun ha => ?_
  constructor
  · intro never h hh eq
    have there := (nested (ord h hh) (hf.1 h hh)).mp (eq.symm ▸ ha)
    exact never ⟨h,List.mem_filter.mpr ⟨hh,there⟩,eq⟩
  · rintro h ⟨i,hi,rfl⟩
    exact h i (sub hi) rfl

end Zodiac.Capacities
