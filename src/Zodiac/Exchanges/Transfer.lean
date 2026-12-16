import Zodiac.Exchanges.Preservation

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

theorem keepCycles (h : invariant m r t) (s : witness k extend x) (f : fits k p)
    (a : has (z32.map k) m) (hp : p = early ∨ p = late) (bd : ∀ c, p c ≤ 7) :
    fits (k ∘ swapSign r t) p := by
  obtain ⟨cy,cap⟩ := (fitsIff s.2.1 bd).mp f
  have stock (c : Char) : (distinctSigns.map (k ∘ swapSign r t)).count c ≤ p c := by
    rw [← List.map_map,(h.2.2.2.2.1.map k).count_eq]
    exact cap c
  refine (fitsIff (remap h s).2.1 bd).mpr ⟨cyclesFrom ?_,stock⟩
  intro d hd
  obtain ⟨held,ways⟩ := h.2.2.2.2.2.2.2 d hd
  rcases ways with same|⟨rfl,real,e,l⟩
  · dsimp only
    rw [Function.comp_apply,held,← List.map_map,(same.map k).count_eq]
    exact actualGap cy hd
  have eq := Or.resolve_left (contains s (totalPins s a) 'O') real
  have one : p ((k ∘ swapSign r t) 'O') = 1 := by
    change swapSign r t 'O' = 'O' at held
    rw [Function.comp_apply,held,← eq]
    rcases hp with rfl|rfl
    · exact e
    exact l
  have bound := stock ((k ∘ swapSign r t) 'O')
  rw [one] at bound
  exact (uniqueGap bound).trans one.symm

theorem transfer (h : invariant m r t) (s : Alternatives.possible p extend x y)
    (a : has y m) (hp : p = early ∨ p = late) (bd : ∀ c, p c ≤ 7) :
    Alternatives.possible p extend x (move r t y) ∧ has (move r t y) m := by
  obtain ⟨k,w,rfl,f⟩ := s
  rw [moved h]
  exact ⟨⟨_,remap h w,rfl,keepCycles h w f a hp bd⟩,keepWords h a⟩

theorem relocated (h : change y z r) (lt : t < 32) :
    change (move r t y) (move r t z) t ∧ atPos (move r t y) t = atPos y r ∧
      atPos (move r t z) t = atPos z r := by
  have swap : flip r t t = r := by by_cases e : t = r <;> simp [flip,e]
  have left := (moveAt y r t lt).trans (congrArg (atPos y) swap)
  have right := (moveAt z r t lt).trans (congrArg (atPos z) swap)
  refine ⟨⟨lt,by rw [left,right]; exact h.2.1,?_⟩,left,right⟩
  intro i hi ne
  have bound := List.mem_range.mp hi
  rw [moveAt y r t bound,moveAt z r t bound]
  apply h.2.2 _ (List.mem_range.mpr (flipLt h.1 lt bound))
  intro bad
  have e := flipped r t i
  rw [bad] at e
  exact ne (e.symm.trans (by by_cases ht : r = t <;> simp [flip,ht]))

end Zodiac.Exchanges
