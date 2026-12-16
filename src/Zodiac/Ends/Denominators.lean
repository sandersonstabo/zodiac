import Zodiac.Ends.Distinct
import Zodiac.Ends.Profiles

namespace Zodiac.Ends

open Rotation Marginal Counting

theorem ndOrders (xs : Word) (nd : xs.Nodup) (n : Nat) :
    (Ordering.arrangements n xs).Nodup := by
  induction n generalizing xs with
  | zero => simp [Ordering.arrangements]
  | succ n ih =>
    rw [Ordering.arrangements]
    apply disjointLists _ _ (fun s => s.headD ' ') nd
    · intro a _
      exact ndMap (ih _ (nd.erase a)) (fun _ _ _ _ h => (List.cons.inj h).2)
    · intro a _ t ht
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp ht
      rfl

def twins (s : Word) := [s.getD 0 ' ', s.getD 2 ' ', s.getD 6 ' ']
def singletons (s : Word) := [s.getD 1 ' ', s.getD 3 ' ', s.getD 5 ' ', s.getD 7 ' ']
def letters (s : Word) := [s.getD 0 ' ', s.getD 1 ' ', s.getD 2 ' ', s.getD 5 ' ', s.getD 6 ' ']

theorem together (x y : Word) (hx : x.length = 3) (hy : y.length = 4) :
    twins (restore x y) = x ∧ singletons (restore x y) = y := by
  cases x with | nil => simp at hx | cons a x =>
  cases x with | nil => simp at hx | cons b x =>
  cases x with | nil => simp at hx | cons c x =>
  cases y with | nil => simp at hy | cons d y =>
  cases y with | nil => simp at hy | cons e y =>
  cases y with | nil => simp at hy | cons f y =>
  cases y with | nil => simp at hy | cons g y =>
  have h : x = [] := List.length_eq_zero_iff.mp (by simpa using hx)
  have k : y = [] := List.length_eq_zero_iff.mp (by simpa using hy)
  subst x
  subst y
  exact ⟨rfl,rfl⟩

theorem ordinary (x : Word) (hx : x.length = 5) : letters (withMarks x) = x := by
  cases x with | nil => simp at hx | cons a x =>
  cases x with | nil => simp at hx | cons b x =>
  cases x with | nil => simp at hx | cons c x =>
  cases x with | nil => simp at hx | cons d x =>
  cases x with | nil => simp at hx | cons e x =>
  have h : x = [] := List.length_eq_zero_iff.mp (by simpa using hx)
  subst x
  rfl

theorem profilesND : profiles.Nodup := by
  have a : occurrences.Nodup := by decide +kernel
  have b : uniqueSigns.Nodup := by decide +kernel
  have get (x) (hx : x ∈ Ordering.arrangements 3 occurrences)
      (y) (hy : y ∈ Ordering.arrangements 4 uniqueSigns) :=
    together x y ((Ordering.listed _ _ a _).mp hx).2.2 ((Ordering.listed _ _ b _).mp hy).2.2
  apply disjointLists _ _ twins (ndOrders _ a _)
  · intro x hx
    apply ndMap (ndOrders _ b _)
    intro y hy z hz e
    exact (get x hx y hy).2.symm.trans ((congrArg singletons e).trans (get x hx z hz).2)
  · intro x hx t ht
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
    exact (get x hx y hy).1

theorem marksND : marked.Nodup := by
  have a : normal.Nodup := by decide +kernel
  have get (x) (hx : x ∈ Ordering.arrangements 5 normal) :=
    ordinary x ((Ordering.listed _ _ a _).mp hx).2.2
  refine ndMap (ndOrders _ a _) ?_
  intro y hy z hz e
  exact (get y hy).symm.trans ((congrArg letters e).trans (get z hz))

set_option maxRecDepth 4096
set_option maxHeartbeats 6500000

theorem denominators : Denominators := by
  have fromProfile : ∀ s ∈ profiles, legal s ∧ profile s := by
    unfold legal selection
    decide +kernel
  have fromMarks : ∀ s ∈ marked, legal s ∧ fixed s := by
    unfold legal selection
    decide +kernel
  refine ⟨⟨profiles,profilesND,by decide +kernel,fun s =>
      ⟨fromProfile s,fun h => coverProfiles s h.1 h.2⟩⟩,
    ⟨marked,marksND,by decide +kernel,fun s =>
      ⟨fromMarks s,fun h => coverMarks s h.1 h.2⟩⟩,
    ⟨_,profilesND.filter fixed,by decide +kernel,?_⟩⟩
  intro s
  have iff : s ∈ profiles ↔ legal s ∧ profile s := ⟨fromProfile s,fun h => coverProfiles s h.1 h.2⟩
  rw [List.mem_filter,iff,and_assoc]

end Zodiac.Ends
