import Zodiac.Copied.Distinct

namespace Zodiac.Copied

open Rotation Runs Window Inverse
open Forward (Near clean fill edits)
open Whole (phrase masks guess)
open Exempt (value)

set_option maxRecDepth 32768
set_option maxHeartbeats 90000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {m u v w x y z : Word} {i j n : Nat} {a b c : Char}

variable {α β : Type}

def pairs (s : List α) (t : List β) := s.flatMap fun p => t.map (p,·)

theorem uniquePairs {s : List α} {t : List β} (u : s.Nodup) (v : t.Nodup) :
    (pairs s t).Nodup := by
  rw [pairs,List.Nodup,List.pairwise_flatMap]
  constructor
  · intro c _
    apply List.pairwise_map.mpr
    exact v.imp fun d w => d (congrArg Prod.snd w)
  apply u.imp
  intro i j e a m b n d
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp n
  exact e (congrArg Prod.fst d)

def choices := pairs ('O'::spare) (pairs spare alternatives)

def sentenceX (q : Choice) := z13.map (assignment q)

instance (q : Choice) : Decidable (separate q) := by
  unfold separate
  infer_instance

def codes (d : Bool) := choices.filter fun q =>
  decide (q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2 ∧ (d → separate q))

def readings (d : Bool) := (codes d).map sentenceX

theorem size (d : Bool) : (readings d).length = if d then 1980 else 2662 := by
  rw [readings,List.length_map]
  cases d <;> decide +kernel

theorem injects {p q : Choice} (h : sentenceX p = sentenceX q) : p = q := by
  exact congrArg (fun y : Word => (atPos y 2,atPos y 4,atPos y 5)) h

theorem unique (d : Bool) : (readings d).Nodup := by
  have nd : choices.Nodup :=
    uniquePairs (by decide +kernel) (uniquePairs (by decide +kernel) (by decide +kernel))
  have v : (codes d).Nodup := List.Pairwise.filter _ nd
  exact List.pairwise_map.mpr (v.imp fun m h => m (injects h))

theorem memPairs {s : List α} {t : List β} {p : α × β} :
    p ∈ pairs s t ↔ p.1 ∈ s ∧ p.2 ∈ t := by
  obtain ⟨i,j⟩ := p
  simp [pairs]

theorem inCodes (d : Bool) (q : Choice) : q ∈ codes d ↔ allowed q ∧ (d → separate q) := by
  simp only [codes,choices,allowed,List.mem_filter,decide_eq_true_eq,memPairs]
  grind

theorem includes (d : Bool) (v : Word) : v ∈ readings d ↔ reads v d := by
  constructor
  · intro m
    obtain ⟨q,p,rfl⟩ := List.mem_map.mp m
    obtain ⟨a,s⟩ := (inCodes d q).mp p
    have t := sufficient (k:=assignment q) a (fun _ _ => rfl)
    exact ⟨_,_,t.1,t.2,fun g => (distinctRule a).mpr (s g),rfl⟩
  rintro ⟨k,z,u,h,g,rfl⟩
  obtain ⟨_,a,c⟩ := (classification _ _).mp ⟨u,h⟩
  have e : z13.map k = sentenceX (selected k) :=
    List.map_congr_left fun _ m => c _ (List.mem_append_left _ m)
  have t := fun b => (distinctRule a).mp ((property e).mp (g b))
  exact List.mem_map.mpr ⟨_,(inCodes d _).mpr ⟨a,t⟩,e.symm⟩

theorem counts : Counts := fun d => ⟨_, unique d, size d, includes d⟩

end Zodiac.Copied
