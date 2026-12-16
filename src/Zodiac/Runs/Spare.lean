import Zodiac.Runs.Paint

namespace Zodiac.Runs

open Rotation

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 2048

variable {e z : Char} {p : SizeProfile} {m : Layout} {t : Trio}

def longPool := "AEINTRD".toList
def shortPool := "BFHPUWY".toList
def allocate (e z : Char) (letters : Word) (n : Nat) :=
  ((letters.erase e).erase z).take n

def enough (pool : Word) (amount : Nat) (g : List Word) (e z : Char) :=
  let xs := allocate e z pool amount
  xs ⊆ pool ∧ e ∉ xs ∧ z ∉ xs ∧ fitting early g xs ∧ fitting late g xs

instance (pool : Word) (amount : Nat) (g : List Word) (e z : Char) :
    Decidable (enough pool amount g e z) := by unfold enough; infer_instance

def highRows (m : Layout) := ((fringe m).drop 2).take 5
def lowRows (m : Layout) := (fringe m).drop 7

theorem selectionTables :
    (∀ m ∈ [Layout.narrow,.wide], ∀ e ∈ (' ' :: longPool), ∀ z ∈ (' ' :: longPool),
      enough longPool 5 (highRows m) e z) ∧
    (∀ m ∈ [Layout.narrow,.wide], ∀ e ∈ (' ' :: shortPool), ∀ z ∈ (' ' :: shortPool),
      enough shortPool 2 (lowRows m) e z) := by
  constructor <;> decide +kernel

theorem trimmed {pool : Word} {n : Nat} {g : List Word}
    (missing : ' ' ∉ pool) (tab : ∀ x ∈ (' ' :: pool), ∀ y ∈ (' ' :: pool), enough pool n g x y) (a b : Char) :
    enough pool n g a b := by
  let repr := fun c => if c ∈ pool then c else ' '
  have member (c) : repr c ∈ ' ' :: pool := by
    unfold repr
    split
    · exact List.mem_cons_of_mem _ (by assumption)
    exact List.mem_cons_self
  have eq (c : Char) (s : Word) (sub : s ⊆ pool) (blank : ' ' ∉ pool) :
      s.erase (repr c) = s.erase c := by
    unfold repr
    split
    · rfl
    rename_i h
    rw [List.erase_of_not_mem (fun m => blank (sub m)),List.erase_of_not_mem (fun m => h (sub m))]
  have norm := tab (repr a) (member a) (repr b) (member b)
  unfold enough allocate at norm ⊢
  rw [eq a pool (List.Subset.refl _) missing,eq b _ List.erase_subset missing] at norm
  obtain ⟨sub,na,nb,h⟩ := norm
  exact ⟨sub,fun x => na (by simpa only [repr,ite_eq_left (sub x)] using x),
    fun x => nb (by simpa only [repr,ite_eq_left (sub x)] using x),h⟩

def spareInk (e z : Char) := allocate e z longPool 5 ++ allocate e z shortPool 2

theorem extra (mode : m ∈ [Layout.narrow,.wide]) (which : older p) (e z : Char) :
    fitting p (highRows m ++ lowRows m) (spareInk e z) ∧
    spareInk e z ⊆ longPool ++ shortPool ∧ e ∉ spareInk e z ∧ z ∉ spareInk e z := by
  obtain ⟨s,a,b,x,y⟩ := trimmed (by decide +kernel : ' ' ∉ longPool) (selectionTables.1 m mode) e z
  obtain ⟨t,c,d,u,v⟩ := trimmed (by decide +kernel : ' ' ∉ shortPool) (selectionTables.2 m mode) e z
  have sep : ∀ i ∈ longPool, ∀ j ∈ shortPool, i ≠ j := by decide +kernel
  refine ⟨?_,?_,by simp [spareInk,a,c],by simp [spareInk,b,d]⟩
  · rcases which with rfl|rfl
    · exact assemble x u (fun i hi j hj => sep i (s hi) j (t hj))
    exact assemble y v (fun i hi j hj => sep i (s hi) j (t hj))
  intro f hf
  exact (List.mem_append.mp hf).elim (fun h => List.mem_append_left _ (s h))
    (fun h => List.mem_append_right _ (t h))

end Zodiac.Runs
