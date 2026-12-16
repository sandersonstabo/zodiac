import Zodiac.Symmetry.Statements
import Zodiac.Orders.Population

namespace Zodiac.Symmetry

open Rotation Orders Counting Multiplicity

set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

theorem inOld {a : Char} : a ∈ old ↔ a ∈ z13 := List.mem_eraseDups

theorem pairs : ∀ a ∈ old, ∀ b ∈ old, PairRule [a,b] ↔ edge a b = false := by
  decide +kernel

theorem fingerprint : Fingerprint := by
  unfold Fingerprint
  decide +kernel

theorem rules {k : Key Char} :
    Solo k ↔ ∀ a ∈ old, ∀ b ∈ old, k a = k b → edge a b = false := by
  rw [solo_iff]
  constructor
  · intro groups a ha b hb eq
    apply (pairs a ha b hb).mp
    have sub : [a,b] ⊆ group k (k b) := by
      intro c hc
      simp at hc
      rcases hc with rfl|rfl
      · exact mem_group.mpr ⟨inOld.mp ha,eq⟩
      exact mem_group.mpr ⟨inOld.mp hb,rfl⟩
    exact fun x hx y hy => groups _ x (sub hx) y (sub hy)
  intro clear c a ha b hb
  obtain ⟨aIn,aEq⟩ := mem_group.mp ha
  obtain ⟨bIn,bEq⟩ := mem_group.mp hb
  have oldA := inOld.mpr aIn
  have oldB := inOld.mpr bIn
  have pair := (pairs a oldA b oldB).mpr (clear a oldA b oldB (aEq.trans bEq.symm))
  exact pair a (by simp) b (by simp)

def paint : Key Char
  | 'A' => 'B'
  | 'E' => 'F'
  | 'N' => 'G'
  | 'z' => 'J'
  | '0' => 'K'
  | 'K' => 'L'
  | 'M' => 'M'
  | _ => 'O'

def unpaint : Key Char
  | 'B' => 'A'
  | 'F' => 'E'
  | 'G' => 'N'
  | 'J' => 'z'
  | 'K' => '0'
  | 'L' => 'K'
  | 'M' => 'M'
  | _ => '['

theorem decode : ∀ a ∈ old, unpaint (paint a) = a := by decide +kernel

def probe (a b : Char) : Key Char := fun c => paint (if c = b then a else c)

def split : Key Char := fun c => paint (if c = 'K' ∨ c = '[' then 'N' else c)

def base (k : Key Char) := Panel.Distinct k ∧ Panel.Fits k Panel.first.2

set_option synthInstance.maxSize 2000 in
instance (k : Key Char) : Decidable (base k) := by
  unfold base Panel.Distinct Panel.Fits
  infer_instance

theorem tests : base paint ∧ base split ∧
    ∀ a ∈ old, ∀ b ∈ old, edge a b = false → base (probe a b) := by
  decide +kernel

theorem works {k : Key Char} (h : base k) (v : View) : admits v k := by
  have valid : Panel.Eligible k := (Panel.filtering k).mpr ⟨h.1,_,Panel.firstRow.1,h.2⟩
  have common := Orders.subset valid
  cases v
  · exact ⟨common.1,(necessary common.2).1⟩
  · exact common
  · exact valid

theorem restrictive {v : View} {k : Key Char} (h : admits v k) (joint : v ≠ .alone) : Shared k := by
  cases v
  · exact False.elim (joint rfl)
  · exact h
  · exact Orders.subset h

theorem edges : Edges := by
  intro v a ha b hb
  constructor
  · rintro ⟨k,h,eq⟩
    apply (rules (k := k)).mp _ a ha b hb eq
    by_cases alone : v = .alone
    · subst v
      exact h.2
    exact (necessary (restrictive h alone).2).1
  intro good
  refine ⟨_,works (tests.2.2 _ ha _ hb good) v,?_⟩
  simp [probe]

end Zodiac.Symmetry
