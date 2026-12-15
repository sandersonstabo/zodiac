import Zodiac.Multiplicity.Advance

namespace Zodiac.Multiplicity

open Rotation

def Remaining (s todo : Word) :=
  todo.Nodup ∧ ∀ i, i ∈ todo ↔ i ∈ z32 ∧ i ∉ s

def Final (s : Word) (k : Key Char) (w : Word) :=
  ∃ g : Key Char, (∀ i ∈ s, g i = k i) ∧ Upper g (z13 ++ z32) ∧ Cycling g ∧ z32.map g = w

variable {s todo w : Word} {k : Key Char} {i a : Char}

theorem step (left : Remaining s (i::todo)) : i ∈ z32 ∧ i ∉ s ∧ Remaining (i::s) todo := by
  obtain ⟨nd,iff⟩ := left
  obtain ⟨seen,outside⟩ := (iff i).mp (by simp)
  obtain ⟨fresh,d⟩ := List.nodup_cons.mp nd
  refine ⟨seen,outside,d,?_⟩
  intro j
  by_cases same : j = i
  · subst j
    simp [fresh]
  simpa [same] using iff j

theorem complete (h : Part s k) (done : Remaining s []) : Enough (Final s k) 1 := by
  have full : z32 ⊆ s := by
    intro j hj
    apply Classical.byContradiction
    intro missing
    exact List.not_mem_nil ((done.2 j).mpr ⟨hj,missing⟩)
  have eq : retain s z32 = z32 :=
    List.filter_eq_self.mpr (fun i hi => by simpa using full hi)
  apply Enough.one (w := z32.map k)
  refine ⟨k,fun _ _ => rfl,?_,?_,rfl⟩
  · intro i hi
    exact h.2.1 i ((List.mem_append.mp hi).elim (fun e => h.1 e) (fun e => full e))
  exact fun b => by simpa only [eq] using h.2.2 b

theorem keep (seen : i ∈ z32) (missing : i ∉ s) (q : Final (i::s) (change k i a) w) :
    Final s k w ∧ outputAt i w = a := by
  obtain ⟨g,still,upper,valid,rfl⟩ := q
  refine ⟨⟨g,?_,upper,valid,rfl⟩,?_⟩
  · intro j hj
    exact (still j (List.mem_cons_of_mem _ hj)).trans (kept missing k a j hj)
  rw [output_value g seen,still i (by simp)]
  simp [change]

theorem singles (h : Part s k) (left : Remaining s todo) (available : ∀ j ∈ todo, j ∉ repeats) :
    Enough (Final s k) (17^todo.length) := by
  induction todo generalizing s k with
  | nil => exact complete h left
  | cons i todo ih =>
    obtain ⟨seen,missing,sub⟩ := step left
    have count := colorCount k
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm,← count]
    apply branches (s := colors k) (distinct _ _) i
    intro a ha
    have next := flexible h missing (available i (by simp)) ha
    have more := ih next sub (fun j hj => available j (List.mem_cons_of_mem _ hj))
    rw [count]
    exact more.widen (fun _ x => keep seen missing x)

theorem both {r u options : Word} (h : Part s k) (left : Remaining s (r ++ u))
    (kind : r ⊆ repeats) (other : ∀ j ∈ u, j ∉ repeats)
    (d : options.Nodup) (safe : ∀ a ∈ options, Fresh s k a) :
    Enough (Final s k) (falling options.length r.length * 17^u.length) := by
  induction r generalizing s k options with
  | nil =>
    rw [List.length_nil,falling,Nat.one_mul]
    exact singles h left other
  | cons i r ih =>
    rw [List.cons_append] at left
    obtain ⟨seen,missing,sub⟩ := step left
    rw [List.length_cons,falling,Nat.mul_assoc]
    apply branches d i
    intro a ha
    have next := simple h missing (kind (by simp)) (safe _ ha)
    have still : ∀ b ∈ options.erase a, Fresh (i::s) (change k i a) b := by
      intro b hb
      obtain ⟨ne,prev⟩ := d.mem_erase_iff.mp hb
      obtain ⟨upper,ok⟩ := safe b prev
      refine ⟨upper,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | old
      · simpa [change] using Ne.symm ne
      rw [kept missing k a j old]
      exact ok _ old
    have more := ih next sub (fun _ hj => kind (List.mem_cons_of_mem _ hj)) (d.erase a) still
    rw [List.length_erase_of_mem ha] at more
    exact more.widen (fun _ x => keep seen missing x)

end Zodiac.Multiplicity
