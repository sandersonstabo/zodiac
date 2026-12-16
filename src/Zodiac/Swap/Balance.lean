import Zodiac.Swap.Count

namespace Zodiac.Swap

open Rotation Orders Panel Counting

def balance (b : Menu) : Menu :=
  ⟨b.a,b.e,b.n,retain b.k b.z,retain b.z b.k,b.m,b.hook⟩

def together (k : Key Char) := Eligible k ∧ Eligible (k ∘ Symmetry.flip)

def apart (a b : Word) := a.all fun c => !b.contains c

theorem separate : ∀ r ∈ arms, ∀ t ∈ arms, r ≠ t →
    (apart r.2.e t.2.e || apart r.2.m t.2.m || apart r.2.hook t.2.hook) = true := by
  set_option maxHeartbeats 4000000 in
  decide +kernel

theorem centered : ∀ r ∈ centers, r.2.z = r.2.k := by decide +kernel

theorem fitted (k : Key Char) (b : Menu) :
    Panel.Fits k (balance b) ↔ Panel.Fits k b ∧ Panel.Fits (k ∘ Symmetry.flip) b := by
  simp only [fit_iff,balance,Function.comp_apply,Catalog.keep]
  change _ ↔ _ ∧ k 'A' ∈ b.a ∧ k 'E' ∈ b.e ∧ k 'N' ∈ b.n ∧
    k 'K' ∈ b.z ∧ k '0' ∈ outer ∧ k 'z' ∈ b.k ∧ k 'M' ∈ b.m ∧ k '[' ∈ b.hook
  grind

theorem centerFit {r : Rule} (hr : r ∈ centers) (k : Key Char) :
    Panel.Fits k r.2 ↔ Panel.Fits (k ∘ Symmetry.flip) r.2 := by
  rw [fit_iff,fit_iff,centered r hr]
  change _ ↔ k 'A' ∈ r.2.a ∧ k 'E' ∈ r.2.e ∧ k 'N' ∈ r.2.n ∧ k 'K' ∈ r.2.k ∧
    k '0' ∈ outer ∧ k 'z' ∈ r.2.k ∧ k 'M' ∈ r.2.m ∧ k '[' ∈ r.2.hook
  grind

theorem different {a b : Word} {x : Char} (h : apart a b = true) (ha : x ∈ a) (hb : x ∈ b) :
    False := by
  have no := List.all_eq_true.mp h x ha
  simp [hb] at no

theorem sameArm {r t : Rule} {k : Key Char} (hr : r ∈ arms) (ht : t ∈ arms)
    (a : Panel.Fits k r.2) (b : Panel.Fits (k ∘ Symmetry.flip) t.2) : r = t := by
  obtain ⟨_,e,_,_,_,_,m,x⟩ := (fit_iff _ _).mp a
  obtain ⟨_,j,_,_,_,_,n,y⟩ := (fit_iff _ _).mp b
  apply Classical.byContradiction
  intro neq
  have either := separate _ hr _ ht neq
  simp only [Bool.or_eq_true] at either
  rcases either with (left|middle)|right
  · exact different left e j
  · exact different middle m n
  exact different right x y

theorem both (k : Key Char) :
    together k ↔ ∃ r ∈ table, InRow (balance r.2) k ∧ ¬collision k := by
  constructor
  · rintro ⟨ok,other⟩
    have miss := (exchanged (Orders.subset ok)).mp (Orders.subset other)
    obtain ⟨good,r,hr,a⟩ := (filtering k).mp ok
    obtain ⟨_,t,ht,b⟩ := (filtering _).mp other
    rcases List.mem_append.mp hr with left|right
    · exact ⟨r,hr,⟨good,(fitted _ _).mpr ⟨a,(centerFit left _).mp a⟩⟩,miss⟩
    rcases List.mem_append.mp ht with left|tail
    · exact ⟨t,ht,⟨good,(fitted _ _).mpr ⟨(centerFit left _).mpr b,b⟩⟩,miss⟩
    have eq := sameArm right tail a b
    subst t
    exact ⟨r,hr,⟨good,(fitted _ _).mpr ⟨a,b⟩⟩,miss⟩
  rintro ⟨r,hr,⟨good,fit⟩,no⟩
  have mem := (fitted _ _).mp fit
  have here := (filtering _).mpr ⟨good,r,hr,mem.1⟩
  have there := (exchanged (Orders.subset here)).mpr no
  exact ⟨here,(filtering _).mpr ⟨((constraints _).mp there).2,r,hr,mem.2⟩⟩

theorem jointText {s : Word} (hs : same s z13) (w : Word) :
    Draw s together w ↔ Draw s Eligible w ∧ Draw (s.map Symmetry.flip) Eligible w := by
  constructor
  · rintro ⟨k,⟨h,j⟩,rfl⟩
    exact ⟨⟨k,h,rfl⟩,⟨_,j,swapped hs⟩⟩
  rintro ⟨⟨k,h,rfl⟩,j,y,eq⟩
  exact ⟨k,⟨h,of_units (linked hs eq) y⟩,rfl⟩

end Zodiac.Swap
