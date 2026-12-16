import Zodiac.Window.Rings

namespace Zodiac.Window

open Rotation Runs Counting

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {x v : Word}

def option (p : SizeProfile) (k : Key Char) (round : Bool) (a : Char) :=
  a ∈ Partial.alphabet ∧ a ∉ (signs.map k).take (firstSet round) ∧
    ((p a = 1 ∧ a ∉ signs.map k) ∨ p a = 3 ∨ p a = 4)

def attach (p : SizeProfile) (k : Key Char) (round : Bool) (a : Char) :=
  sideRing round (p a) (project k a (extras round))

theorem prefixFree {a : Char} {round : Bool} (off : a ∉ (signs.map k).take (firstSet round)) :
    a ≠ k 'A' ∧ a ≠ k 'N' ∧ a ≠ k '0' ∧ a ≠ k 'K' := by
  have first : (signs.map k).take 4 ⊆ (signs.map k).take (firstSet round) := by
    have small : 4 ≤ firstSet round := by cases round <;> decide +kernel
    have sub := List.take_subset 4 ((signs.map k).take (firstSet round))
    rwa [List.take_take,Nat.min_eq_left small] at sub
  have no : a ∉ [k 'A',k 'N',k '0',k 'K'] := fun h => off (first h)
  simpa using no

theorem allTags (round : Bool) : ((signs.take (firstSet round)) ++ extras round) = signs := by
  cases round <;> decide +kernel

theorem splitSlot {a s : Char} {round : Bool} (off : a ∉ (signs.map k).take (firstSet round))
    (present : s ∈ anchor extend) : s ∈ project k a (extras round) ↔ seed k s = a := by
  have extrasIn : extras round ⊆ signs := by cases round <;> decide +kernel
  have original (c : Char) (hc : c ∈ signs) : seed k c = k c :=
    List.map_inj_left.mp (seedAgrees k) c hc
  have drops := prefixFree off
  constructor
  · intro hit
    obtain ⟨m,e⟩ := List.mem_filter.mp hit
    exact (original _ (extrasIn m)).trans (of_decide_eq_true e)
  intro eq
  rcases List.mem_append.mp present with mem|mem
  · rw [original _ mem] at eq
    rw [← allTags round] at mem
    rcases List.mem_append.mp mem with before|after'
    · apply False.elim
      apply off
      rw [← List.map_take]
      exact List.mem_map.mpr ⟨_,before,eq⟩
    exact List.mem_filter.mpr ⟨after',decide_eq_true eq⟩
  have raw : bonus extend ⊆ ['L','P','W'] := by cases extend <;> decide +kernel
  have seen := raw mem
  simp at seen
  rcases seen with rfl|rfl|rfl
  · exact (drops.2.1 eq.symm).elim
  · exact (drops.2.2.1 eq.symm).elim
  exact (drops.2.2.2 eq.symm).elim

theorem markSide (s : simple k) {round : Bool} {a : Char} (legal : option p k round a)
    (extend : Bool) :
    certified extend p k a (attach p k round a) ∧
    (∀ c ∈ attach p k round a, c ∉ anchor extend → c ∈ side round) ∧
    mark round ∈ attach p k round a := by
  have raw : (p a = 1 ∧ project k a (extras round) = []) ∨ p a = 3 ∨ p a = 4 := by
    rcases legal.2.2 with ⟨m,off⟩|u
    · refine .inl ⟨m,?_⟩
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro c hc
      obtain ⟨mem,eq⟩ := List.mem_filter.mp hc
      have sub : extras round ⊆ signs := by cases round <;> decide +kernel
      exact off (List.mem_map.mpr ⟨_,sub mem,of_decide_eq_true eq⟩)
    exact .inr u
  obtain ⟨⟨cy,size,old,sub⟩,m⟩ := edge round extend _ _ (tagsOf k s round a) raw
  exact ⟨⟨cy,size,fun _ h => (old _ h).trans (splitSlot legal.2.1 h)⟩,sub,m⟩

theorem beforeA (s : simple k) {c : Char} (m : c ∈ anchor extend) :
    seed k c = k 'A' ↔ c = 'A' := by
  have seen : 'A' ∈ z13 := by decide +kernel
  refine ⟨?_,by rintro rfl; rfl⟩
  intro eq
  rcases List.mem_append.mp m with mem|mem
  · exact s c ((signsSeen c).mp mem) 'A' seen ((List.map_inj_left.mp (seedAgrees k) c mem).symm.trans eq)
  have raw : bonus extend ⊆ ['L','P','W'] := by cases extend <;> decide +kernel
  have h := raw mem
  simp at h
  rcases h with rfl|rfl|rfl
  · exact ((by decide +kernel : 'N' ≠ 'A') (s 'N' (by decide +kernel) 'A' seen eq)).elim
  · exact ((by decide +kernel : '0' ≠ 'A') (s '0' (by decide +kernel) 'A' seen eq)).elim
  exact ((by decide +kernel : 'K' ≠ 'A') (s 'K' (by decide +kernel) 'A' seen eq)).elim

theorem markFirst (s : simple k) (extend pair : Bool) (ne : 2 ≤ p (k 'A')) (hi : p (k 'A') ≤ 7)
    (longer : if pair then 3 ≤ p (k 'A') else p (k 'A') ≤ 4) :
    certified extend p k (k 'A') (mainRing pair (p (k 'A'))) ∧
    (∀ c ∈ mainRing pair (p (k 'A')), c ∉ anchor extend → c ∈ leftOvers pair) ∧
    'C' ∈ mainRing pair (p (k 'A')) ∧ (pair → '9' ∈ mainRing pair (p (k 'A'))) := by
  obtain ⟨⟨cy,size,old,sub⟩,m⟩ := ring pair extend _ ne hi longer
  exact ⟨⟨cy,size,fun _ h => (old _ h).trans (List.mem_singleton.trans (beforeA s h).symm)⟩,sub,m⟩

end Zodiac.Window
