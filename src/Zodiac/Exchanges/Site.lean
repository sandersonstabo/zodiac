import Zodiac.Exchanges.Protected

namespace Zodiac.Exchanges

open Rotation Runs Counting Window Inverse Terms
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}
open Alternatives

variable {z : Word} {m : Shape}

theorem site (d : disjointBlocks m) (h : twoReadings extend x y z)
    (a : has y m) (b : has z m) (one : change y z r) :
    m ∈ Alternatives.close ∧ r ∈ slots m ∧ atPos z r = lead m := by
  have mem := (near extend m).mp ⟨d,x,y,z,r,h,a,b,one⟩
  obtain ⟨lo,hi,same,_,unit⟩ := replacement _ _ _ _ _ _ d h a b one
  obtain ⟨⟨cy,_,_⟩,⟨cz,_,_⟩⟩ := eachSide h
  have outer := stays h one
  obtain ⟨_,p,q⟩ := joined cy cz one (d:=(5,13)) (by decide +kernel)
  change 5 ≠ r at p
  change 13 ≠ r at q
  refine ⟨mem,List.mem_filter.mpr ⟨?_,decide_eq_true ?_⟩,same⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  exact ⟨noInside one cy cz a.1 b.1,noInside one cy cz a.2 b.2,fun eq => (unit eq).2,
    fun eq => twoOff mem eq h a b one hi outer⟩

theorem onBoard (hi : r < 32) :
    atPos (z32.map k) r = k (atPos z32 r) := by
  have e : r < z32.length := hi
  rw [Inverse.aligned e,Inverse.atIndex e]

theorem payable (s : witness k extend x) (f : fits k early) (c : Char) :
    (distinctSigns.map k).count c ≤ early c :=
  ((fitsIff s.2.1 (monotone (pad:=false)).1.2).mp f).2 c

theorem unfilled (sub : includes l k) (mem : b ∈ w) (openSlot : l b = ' ') :
    (visible l w).count (k b) < (w.map k).count (k b) := by
  induction w with
  | nil => contradiction
  | cons c rest ih =>
    change ((l c :: rest.map l).filter _).count (k b) < (k c :: rest.map k).count (k b)
    rw [List.filter_cons,List.count_cons]
    rcases List.mem_cons.mp mem with eq|later
    · subst c
      have h := (kept sub rest).count_le (k b)
      simp only [visible] at h
      simp [openSlot]
      exact Nat.lt_succ_of_le h
    have h := ih later
    unfold visible at h
    split
    · rename_i ne
      rw [Or.resolve_left (sub c) (bne_iff_ne.mp ne),List.count_cons]
      omega
    omega

theorem spare (mem : m ∈ Alternatives.close) (slot : r ∈ slots m)
    (s : witness k extend x) (f : fits k early) (a : has (z32.map k) m) :
    let c := k (atPos z32 r)
    (visible (partialKey (form m)) distinctSigns).count c < early c ∧ c ∈ Partial.alphabet := by
  have check : ∀ t ∈ Alternatives.close, ∀ i ∈ slots t, atPos z32 i ∈ distinctSigns ∧
      partialKey (form t) (atPos z32 i) = ' ' := by decide +kernel
  obtain ⟨seen,blank⟩ := check m mem r slot
  have lt := unfilled (contains s (totalPins s a)) seen blank
  have le := Nat.lt_of_lt_of_le lt (payable s f _)
  refine ⟨le,?_⟩
  have all : (Lapses.key.map Prod.snd) ⊆ Partial.alphabet := by decide +kernel
  exact all (List.count_pos_iff.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) le))

end Zodiac.Exchanges
