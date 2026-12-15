import Zodiac.Agreement.Statements

namespace Zodiac.Agreement

theorem bound (xs cs : List Char) (c : Char) (hc : c ∈ cs) :
    lost xs (pick xs cs) ≤ lost xs c := by
  induction cs with
  | nil => contradiction
  | cons f cs ih =>
    rw [pick]
    have alt := List.mem_cons.mp hc
    rcases alt with rfl|ht
    · simp only;split <;> omega
    · specialize ih ht
      simp only
      split <;> omega

theorem absent (xs : List Char) (c : Char) (hc : c ∉ xs) : lost xs c = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ne : c ≠ x := fun e => hc (by simp [e])
    have ht : c ∉ xs := fun he => hc (by simp [he])
    have h := ih ht
    simp [lost,Ne.symm ne] at h ⊢
    exact h

theorem winner (xs : Evidence) (s c : Char) :
    lost (votes xs s) (mode xs s) ≤ lost (votes xs s) c := by
  by_cases hc : c ∈ votes xs s
  · exact bound _ _ c hc
  rw [absent _ _ hc]
  exact List.countP_le_length

def remaining (xs : Evidence) (s : Char) := xs.filter (fun t => t.1 != s)

theorem splitCost (xs : Evidence) (s : Char) (k : Key Char) :
    mismatches k xs = lost (votes xs s) (k s) + mismatches k (remaining xs s) := by
  induction xs with
  | nil => rfl
  | cons f xs ih =>
    rcases f with ⟨u,v⟩
    simp only [mismatches,lost,votes,remaining] at *
    by_cases h : u = s
    · subst u
      simp [List.countP_cons,ih]
      split <;> grind
    · simp [h,ih,Nat.add_left_comm]

def replace (k : Key Char) (s c : Char) : Key Char := fun x => if x = s then c else k x

theorem unchanged {xs : Evidence} (k g : Key Char) (eq : ∀ t ∈ xs, k t.1 = g t.1) :
    mismatches k xs = mismatches g xs := by
  unfold mismatches
  congr 1
  apply List.map_congr_left
  intro a ha
  rw [eq a ha]

theorem substituted (xs : Evidence) (k : Key Char) (s c : Char) :
    mismatches (replace k s c) xs = lost (votes xs s) c + mismatches k (remaining xs s) := by
  rw [splitCost _ s]
  have same : mismatches (replace k s c) (remaining xs s) = mismatches k (remaining xs s) := by
    apply unchanged
    intro t ht
    have ne := bne_iff_ne.mp (List.mem_filter.mp ht).2
    simp [replace,ne]
  simp [same,replace]

def repair (g k : Key Char) : List Char → Key Char
  | [] => k
  | c::cs => replace (repair g k cs) c (g c)

theorem improved {xs : Evidence} {g : Key Char}
    (opt : ∀ s c, lost (votes xs s) (g s) ≤ lost (votes xs s) c) (k : Key Char)
    (cs : List Char) : mismatches (repair g k cs) xs ≤ mismatches k xs := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons s cs ih =>
    apply Nat.le_trans _ ih
    rw [repair,substituted,splitCost xs s (repair g k cs)]
    exact Nat.add_le_add_right (opt s _) _

theorem repaired (g k : Key Char) (cs : List Char) (s : Char) (hs : s ∈ cs) :
    repair g k cs s = g s := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    by_cases e : s = c
    · simp [repair,replace,e]
    · simp [repair,replace,e,ih (List.mem_cons.mp hs |>.resolve_left e)]

theorem minimal {xs : Evidence} {g : Key Char}
    (opt : ∀ s c, lost (votes xs s) (g s) ≤ lost (votes xs s) c) (k : Key Char) :
    mismatches g xs ≤ mismatches k xs := by
  have e : mismatches g xs = mismatches (repair g k (xs.map Prod.fst)) xs := by
    apply unchanged
    intro t ht
    exact (repaired _ _ _ _ (List.mem_map.mpr ⟨t,ht,rfl⟩)).symm
  rw [e]
  exact improved opt _ _

theorem optimal : Optimal :=
  fun xs => ⟨minimal (winner xs),mode xs,rfl⟩

theorem characterization : Characterization := by
  intro xs k
  constructor
  · intro eq s c
    have le := (optimal xs).1 (replace k s c)
    rw [← eq,substituted,splitCost xs s k] at le
    omega
  · intro opt
    exact Nat.le_antisymm (minimal opt _) ((optimal xs).1 _)

end Zodiac.Agreement
