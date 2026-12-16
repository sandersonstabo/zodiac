import Zodiac.Amend.Form

namespace Zodiac.Amend

open Rotation Runs Counting Window Inverse Terms Projection
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 58000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

namespace Form

variable {u : Form} {q d : Char} {i₁ i₂ : Nat} {hasH : Bool}

def hidden (k : Key Char) (a : Char) := [k '[',k 'M'].count a

def budgetFor (a : Char) :=
  (if a ∈ multiple ∧ a ≠ 'D' then 2 else 1)

def space (u : Form) (a : Char) (i₂ : Nat) (hasH : Bool) (c : Char) :=
  (if c = u.nine ∧ u.nine ≠ a then i₂ else
    if c = 'H' ∧ !hasH then 0 else if u.far ∧ c = 'I' then 1 else budgetFor c) + (if u.far ∧ c = 'E' then 1 else 0)

def hasShape (u : Form) (a : Char) (i₂ : Nat) :=
  u.nine ∈ long ∧ a ∈ long ∧ u.common ⊆ Runs.active ∧
  u.common.count a + 2 = firstSize a ∧
  (u.nine ≠ a → u.common.count u.nine + i₂ = firstSize u.nine)

def fitsOrdinary (u : Form) (a : Char) (i₂ : Nat) (hasH : Bool) (q : Char) :=
  ∀ c ∈ u.common, c ≠ q → u.space a i₂ hasH c + u.common.count c ≤ sharedSize false c

def insideFixed (u : Form) (a q : Char) (i₁ : Nat) :=
  q ∈ long ∧ a ≠ q ∧ u.nine ≠ q ∧
  u.inside.count q + i₁ + 1 = firstSize q ∧ u.common.count q = u.inside.count q

def insideSpare (u : Form) :=
  ∀ q ∈ lone true, q ∉ u.common ∧ q ∉ u.inside

def correct (u : Form) (a q : Char) (i₁ i₂ : Nat) (hasH : Bool) :=
  u.hasShape a i₂ ∧ u.fitsOrdinary a i₂ hasH q ∧ u.insideFixed a q i₁

def free (u : Form) (a : Char) (i₂ : Nat) (hasH : Bool) :=
  u.hasShape a i₂ ∧ u.fitsOrdinary a i₂ hasH ' ' ∧ u.insideSpare

instance (u : Form) (a q : Char) (i₁ i₂ : Nat) (hasH : Bool) :
    Decidable (u.correct a q i₁ i₂ hasH) := by
  unfold correct hasShape fitsOrdinary insideFixed
  infer_instance

instance (u : Form) (a : Char) (i₂ : Nat) (hasH : Bool) :
    Decidable (u.free a i₂ hasH) := by
  unfold free hasShape fitsOrdinary insideSpare
  infer_instance

def distinctPool := "BFPUWY".toList

def reserve (k : Key Char) (d : Char) := d ∈ distinctPool ∧ d ∉ signs.map k

def anchor (u : Form) (k : Key Char) (q : Char) (i₁ i₂ : Nat) (hasH : Bool) :=
  q ∉ root k ∧ hidden k q = i₁ ∧
  (u.nine ≠ k 'A' → u.nine ∉ root k ∧ hidden k u.nine = i₂) ∧
  (hasH = false → 'H' ∉ signs.map k) ∧ (u.far = true → k 'E' = 'I')

def ready (u : Form) (pad extend : Bool) (k : Key Char) (q : Char) (i₁ i₂ : Nat) (hasH : Bool) :=
  base pad extend k ∧ openD extend k ∧ u.hasShape (k 'A') i₂ ∧
  u.fitsOrdinary (k 'A') i₂ hasH q ∧ u.anchor k q i₁ i₂ hasH ∧ q ∈ Partial.alphabet ∧
  k 'A' ≠ q ∧ u.nine ≠ q ∧
  u.inside.count q + i₁ + 1 = small pad q ∧ small pad q = large pad q ∧
  u.common.count q = u.inside.count q ∧ (q ∈ lone pad ∨ q ∈ long)

theorem uniqueIn (m : q ∈ lone pad) : q ∈ lone true ∧ q ∉ long ∧
    q ∈ Partial.alphabet ∧ small pad q = 1 ∧ large pad q = 1 := by
  revert q
  cases pad <;> decide +kernel

theorem sizes (pad : Bool) (m : a ∈ long) :
    a ∈ Partial.alphabet ∧ small pad a = firstSize a ∧ large pad a = firstSize a := by
  revert a
  cases pad <;> decide +kernel

theorem regular (b : base pad extend k) (d : openD extend k)
    (check : u.correct (k 'A') q i₁ i₂ hasH) (h : u.anchor k q i₁ i₂ hasH) :
    u.ready pad extend k q i₁ i₂ hasH := by
  obtain ⟨s,p,m,a,n,c,l⟩ := check
  obtain ⟨alpha,one,two⟩ := sizes pad m
  exact ⟨b,d,s,p,h,alpha,a,n,c.trans one.symm,one.trans two.symm,l,.inr m⟩

theorem absent (z : q ∉ signs.map k) : q ∉ root k ∧ hidden k q = 0 := by
  have no (s : Char) (hs : s ∈ signs) : k s ≠ q := fun e => z (List.mem_map.mpr ⟨_,hs,e⟩)
  exact ⟨fun h => z (List.take_subset _ _ h),by simp [hidden,no '[' (by decide +kernel),no 'M' (by decide +kernel)]⟩

theorem fresh (b : base pad extend k) (d : openD extend k)
    (check : u.free (k 'A') i₂ hasH) (m : q ∈ lone pad) (z : q ∉ signs.map k)
    (n : u.nine ≠ k 'A' → u.nine ∉ root k ∧ hidden k u.nine = i₂)
    (v : hasH = false → 'H' ∉ signs.map k)
    (late : u.far = true → k 'E' = 'I') : u.ready pad extend k q 0 i₂ hasH := by
  obtain ⟨s,p,x⟩ := check
  obtain ⟨l,j,a,one,two⟩ := uniqueIn m
  obtain ⟨h,g⟩ := x q l
  have t := List.count_eq_zero_of_not_mem g
  refine ⟨b,d,s,?_,⟨(absent z).1,(absent z).2,n,v,late⟩,a,?_,?_,by omega,by omega,
    (List.count_eq_zero_of_not_mem h).trans t.symm,.inl m⟩
  · intro c hc _
    exact p c hc fun eq => (by decide +kernel : ' ' ∉ Runs.active) (eq ▸ s.2.2.1 hc)
  · exact fun eq => j (eq ▸ b.2)
  exact fun eq => j (eq ▸ s.1)

end Form

end Zodiac.Amend
