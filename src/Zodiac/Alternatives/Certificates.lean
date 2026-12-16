import Zodiac.Alternatives.Double

namespace Zodiac.Alternatives

open Rotation Runs Counting Window Inverse Terms
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

def verified (p : SizeProfile) (y : Word) (a : Char) :=
  copiesAgree y ∧ y ⊆ Partial.alphabet ∧ a ∈ Partial.alphabet ∧
  (signs.map (fromY y a)).Nodup ∧ atPos y 8 = atPos y 0 ∧ a = atPos y 30 ∧
  cycles p y ∧ ∀ b ∈ (distinctSigns.map (fromY y a)).eraseDups,
    (distinctSigns.map (fromY y a)).count b ≤ p b

instance (p : SizeProfile) (y : Word) (a : Char) : Decidable (verified p y a) := by
  unfold verified copiesAgree cycles
  infer_instance

theorem realize (bound : ∀ a, p a ≤ 7) (h : verified p y a) :
    possible p extend (inferred y a) y := by
  obtain ⟨cy,alpha,valid,nd,h0,h6,c,counts⟩ := h
  have first : holdsStart extend (fromY y a) := ⟨h0.symm,rfl,rfl,fun _ => h6.symm⟩
  have emit := original cy a
  have s := simpleOf nd
  refine ⟨_,⟨asAlphabet cy alpha valid,s,makesRun first,spelled y a⟩,emit,?_⟩
  apply (fitsIff s bound).mpr
  rw [emit]
  refine ⟨c,?_⟩
  intro b
  by_cases mem : b ∈ distinctSigns.map (fromY y a)
  · exact counts b (List.mem_eraseDups.mpr mem)
  rw [List.count_eq_zero_of_not_mem mem]
  exact Nat.zero_le _

structure Sample where
  spec : Shape
  first : String
  second : String
  letter : Char

def confirmed (n : Nat) (s : Sample) :=
  let y := s.first.toList
  let z := s.second.toList
  disjointBlocks s.spec ∧ has y s.spec ∧ has z s.spec ∧
    verified early y s.letter ∧ verified late z s.letter ∧
    inferred y s.letter = inferred z s.letter ∧
    ((List.range 32).filter (fun i => atPos y i != atPos z i)).length = n

instance (n : Nat) (s : Sample) : Decidable (confirmed n s) := by
  unfold confirmed disjointBlocks has wordBlocks Terms.position Terms.apart
  infer_instance

theorem samples {checks : List Sample} {m : Shape} (ok : ∀ s ∈ checks, confirmed n s)
    (mem : m ∈ checks.map Sample.spec) : arises extend m n := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
  obtain ⟨legal,b,c,f,g,e,d⟩ := ok _ hs
  refine ⟨legal,_,_,_,⟨realize (monotone (pad := false)).1.2 f,?_⟩,b,c,d⟩
  rw [e]
  exact realize (monotone (pad := false)).2.1.2 g

theorem driftIff {m : Shape} : drift extend m ↔ arises extend m 1 := by
  unfold drift arises
  refine and_congr_right (fun _ => exists_congr fun x => exists_congr fun y => exists_congr fun z => ?_)
  constructor
  · rintro ⟨j,h,p,q,hj,neq,rest⟩
    refine ⟨h,p,q,List.length_eq_one_iff.mpr ⟨j,?_⟩⟩
    have m : j ∈ (List.range 32).filter (fun i => atPos y i != atPos z i) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hj,bne_iff_ne.mpr neq⟩
    have nd := (List.nodup_range (n:=32)).filter (fun i => atPos y i != atPos z i)
    generalize eq : List.filter _ _ = l at nd m ⊢
    have all : ∀ i ∈ l, i = j := by
      intro i hi
      rw [← eq] at hi
      obtain ⟨bound,ne⟩ := List.mem_filter.mp hi
      exact Classical.byContradiction fun bad => bne_iff_ne.mp ne (rest i bound bad)
    cases l with
    | nil => simp at m
    | cons i tail =>
      obtain rfl := all i (by simp)
      cases tail with
      | nil => rfl
      | cons u v =>
        have e := all u (by simp)
        simp [e] at nd
  rintro ⟨h,p,q,n⟩
  obtain ⟨j,e⟩ := List.length_eq_one_iff.mp n
  have m : j ∈ (List.range 32).filter (fun i => atPos y i != atPos z i) := by rw [e]; simp
  obtain ⟨b,ne⟩ := List.mem_filter.mp m
  refine ⟨j,h,p,q,List.mem_range.mp b,bne_iff_ne.mp ne,?_⟩
  intro i hi neq
  apply Classical.byContradiction
  intro bad
  have yes : i ∈ (List.range 32).filter (fun t => atPos y t != atPos z t) :=
    List.mem_filter.mpr ⟨hi,bne_iff_ne.mpr bad⟩
  rw [e] at yes
  exact neq (List.mem_singleton.mp yes)

end Zodiac.Alternatives
