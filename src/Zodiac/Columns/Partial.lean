import Zodiac.Columns.Population
import Zodiac.Columns.Transfer

namespace Zodiac.Columns

open Misprint Counting

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

def agreesAt (k : Key Char) (t : Mark) := k t.1 = t.2

def consistent : List Mark → Bool
  | [] => true
  | (c,l) :: tail =>
    match tail.lookup c with
    | some v => l == v && consistent tail
    | none => consistent tail

theorem readFirst {xs : List Mark} {c l : Char} (h : xs.lookup c = some l) : (c,l) ∈ xs := by
  obtain ⟨u,v,rfl,_⟩ := List.lookup_eq_some_iff.mp h
  simp

theorem noMore {xs : List Mark} {c : Char} (h : xs.lookup c = none) :
    ∀ x ∈ xs, x.1 ≠ c := by
  intro x hx
  exact Ne.symm (bne_iff_ne.mp (List.lookup_eq_none_iff.mp h x hx))

theorem validKey (xs : List Mark) :
    consistent xs = true ↔ ∃ k : Key Char, ∀ t ∈ xs, agreesAt k t := by
  induction xs with
  | nil => exact ⟨fun _ => ⟨id,by simp⟩,fun _ => rfl⟩
  | cons f xs ih =>
    rcases f with ⟨c,l⟩
    rw [consistent]
    cases h : xs.lookup c with
    | none =>
      simp only [ih]
      constructor
      · rintro ⟨k,good⟩
        refine ⟨fun a => if a = c then l else k a,?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with e | e
        · subst x; simp [agreesAt]
        · simp [agreesAt,noMore h x e,show k x.1 = x.2 from good x e]
      · exact fun ⟨k,good⟩ => ⟨k,fun t ht => good t (by simp [ht])⟩
    | some v =>
      simp only [Bool.and_eq_true,beq_iff_eq,ih]
      constructor
      · rintro ⟨rfl,k,good⟩
        exact ⟨k,fun x hx => good x ((List.mem_cons.mp hx).elim (fun e => e ▸ readFirst h) id)⟩
      · rintro ⟨k,good⟩
        have tail := fun t ht => good t (List.mem_cons_of_mem _ ht)
        exact ⟨(good _ (by simp : (c,l) ∈ (c,l)::xs)).symm.trans (tail _ (readFirst h)),k,tail⟩

def fixedReadings : List Mark := [('A','W'),('M','H'),('E','E'),('z','D')]

def constraints (p : Placement) :=
  ((glyphs p).map (fun t => (original t.1,t.2))) ++ fixedReadings

theorem transfer (k : Key Char) :
    (∀ t ∈ fixedReadings, agreesAt k t) ↔ (∀ c ∈ carried, c ∈ z13 → k c = old c) := by
  have eq : ((carried.filter (fun c => z13.contains c)).map (fun c => (c,old c))) = fixedReadings := by
    rw [same]
    decide +kernel
  rw [← eq]
  simp only [List.forall_mem_map,List.mem_filter,List.contains_iff_mem,and_imp,agreesAt]

theorem feasible (p : Placement) :
    consistent (constraints p) = true ↔
      ∃ k : Key Char, (∀ c ∈ carried, c ∈ z13 → k c = old c) ∧ score k p = 0 := by
  rw [validKey]
  apply exists_congr
  intro k
  rw [← transfer,score,List.countP_eq_zero,spell]
  simp only [constraints,List.forall_mem_append,List.forall_mem_map,bne_iff_ne,Decidable.not_not,agreesAt,and_comm]

def admitted := placements.filter (fun p => consistent (constraints p))

theorem population : placements.Nodup := by
  exact List.Pairwise.filter _ (cartesianNd (List.nodup_range' 1) (List.nodup_range' 1))

theorem partialResult : Partial := by
  refine ⟨admitted,List.Pairwise.filter _ population,by decide +kernel,fun p => ?_⟩
  rw [admitted,List.mem_filter,feasible]
  exact and_congr_left' ⟨fun hp => of_decide_eq_true (List.mem_filter.mp hp).2, includes⟩

end Zodiac.Columns
