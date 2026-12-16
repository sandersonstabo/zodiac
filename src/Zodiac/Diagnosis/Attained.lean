import Zodiac.Diagnosis.Exceptions

namespace Zodiac.Diagnosis

open Rotation Controls Overlap

set_option maxRecDepth 32768
set_option maxHeartbeats 108000000
set_option synthInstance.maxSize 2048

variable {α : Type} [DecidableEq α] {k : Key α} {u v w x y z : Word} {i j n : Nat} {a b c : Char}

def origin (d : Code) (j : Nat) :=
  let v := window d j
  if d = .printed then v.eraseIdx 6 else v

def switch (x : Word) (i j : Nat) := (x.set i (x.getD j ' ')).set j (x.getD i ' ')

def arranged (d : Code) (j : Nat) :=
  let z := origin d j
  if d = .printed then switch z 7 16 else switch z (220-j) (231-j)

def check (k : Key Char) (x y : Word) (a : Char) :=
  let t := project k a (y++x).eraseDups
  t.Nodup ∧ List.IsInfix (project k a x) (copies t 4) ∧
    List.IsInfix (project k a y) (copies t 4)

instance (k : Key Char) (x y : Word) (a : Char) : Decidable (check k x y a) := by
  unfold check
  infer_instance

def fits (k : Key Char) (x y : Word) :=
  (x++y).map k ⊆ Partial.alphabet ∧ ∀ a ∈ Partial.alphabet, check k x y a

instance (k : Key Char) (x y : Word) : Decidable (fits k x y) := by
  unfold fits
  infer_instance

theorem solved {k : Key Char} (h : fits k x y) : joint x y k := by
  intro a
  by_cases p : a ∈ Partial.alphabet
  · obtain ⟨n,m,g⟩ := h.2 _ p
    exact ⟨_,n,⟨4,m⟩,⟨4,g⟩⟩
  have none (v : Word) (s : v ⊆ x++y) : project k a v = [] := by
    rw [project,List.filter_eq_nil_iff]
    intro d r
    have ne : k d ≠ a := fun e => p (h.1 (List.mem_map.mpr ⟨_,s r,e⟩))
    simp [ne]
  rw [none x (by simp),none y (by simp)]
  exact ⟨[],.nil,⟨0,List.nil_infix⟩,⟨0,List.nil_infix⟩⟩

theorem examples (d : Code) : ∀ p ∈ locations d, loose d p.1 p.2 = true →
    origin d p.2 ∈ removals (window d p.2) ∧
    (arranged d p.2).Perm (origin d p.2) ∧
    fits (decode d) (sample d p.1) (arranged d p.2) := by
  cases d <;> decide +kernel

theorem attained : Attained := by
  intro d i j p l
  have a : (i,j) ∈ locations d := found d ▸ (listPair d i j).mpr p
  obtain ⟨e,u,v⟩ := examples d _ a l
  exact ⟨_,(options _ _).mp e,_,u,solved v⟩

end Zodiac.Diagnosis
