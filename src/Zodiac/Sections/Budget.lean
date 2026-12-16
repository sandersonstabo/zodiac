import Zodiac.Sections.Masks

namespace Zodiac.Sections

open Rotation Runs Window Inverse
open Conjunction (begins target)
open Attestation (utterance lexicon second)
open Outside (beginning ending exact relaxed)
open Unlink (pair joint third fourth links free)
open Forward (Near edits clean)

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend two : Bool} {p q u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char} {ws vs ls rs : List Word}

def privateSigns := "ENz0K[".toList
def middle := "AMf8?ORTGX6FDVj%H".toList
def shortSet := [Attestation.first,second,third,fourth]

structure Frame (pad : Bool) (v x : Word) (k : Key Char) : Prop where
  key : pair pad v none k
  text : z13.map k = x
  short : x ∈ shortSet

theorem frame (h : joint pad v form ws x y) : ∃ k, Frame pad v x k ∧ z32.map k = y := by
  obtain ⟨rfl,t⟩ := Unlink.necessary h
  obtain ⟨k,g,e,u⟩ := h.2.2
  exact ⟨k,⟨g,e,by rcases t with rfl|rfl|⟨_,rfl|rfl⟩ <;> decide +kernel⟩,u⟩

theorem shown (f : Frame pad v x k) : middle.map k = target none := by
  have p := f.key.2.2.2.2.2.2
  rw [← List.map_drop,← List.map_take] at p
  exact p

theorem budget (f : Frame pad v x k) (a : Char) :
    (spare.map k).count a + (privateSigns.map k).count a + (target none).count a ≤ sharedSize pad a := by
  have h := f.key
  have b := ((fitsBoth h.2.1 pad).mp ⟨h.2.2.2.1,h.2.2.2.2.1⟩).2.2 a
  have order : distinctSigns.Perm (spare ++ privateSigns ++ middle) := by decide +kernel
  rw [(order.map k).count_eq a,List.map_append,List.map_append,List.count_append,List.count_append,shown f] at b
  exact b

def extra (x : Word) := [atPos x 1,atPos x 2,atPos x 3,atPos x 4,atPos x 5,atPos x 9]

theorem charge (f : Frame pad v x k) : privateSigns.map k = extra x := by
  rw [← f.text]
  rfl

theorem lowCost (pad : Bool) : ∀ w ∈ shortSet, ∀ a ∈ Partial.alphabet,
    1 + (extra w).count a + (target none).count a ≤ sharedSize pad a → a ∈ pool := by
  cases pad <;> decide +kernel

theorem spaces (f : Frame pad v x k) : spare.map k ⊆ pool := by
  intro a m
  have n := budget f a
  rw [charge f] at n
  have p := List.count_pos_iff.mpr m
  apply lowCost pad _ f.short _ _ (by omega)
  obtain ⟨s,h,rfl⟩ := List.mem_map.mp m
  exact f.key.1 _ ((show spare ⊆ z13 ++ z32 by decide +kernel) h)

theorem cycles (f : Frame pad v x k) : Inverse.cycles (small pad) (z32.map k) ∧
    Inverse.cycles (large pad) (z32.map k) := by
  have h := f.key
  have g := (fitsBoth h.2.1 pad).mp ⟨h.2.2.2.1,h.2.2.2.2.1⟩
  exact ⟨g.1,g.2.1⟩

theorem loops (f : Frame pad v x k) : k 'C' ∈ loop ∧ k '9' ∈ loop := by
  obtain ⟨a,b⟩ := cycles f
  have l : ∀ d ∈ pool, small pad d = large pad d → 0 < small pad d → d ∈ loop := by
    cases pad <;> decide +kernel
  have t : ∀ c ∈ ['C','9'], k c ∈ pool ∧ 0 < small pad (k c) := by
    have sub : ['C','9'] ⊆ spare := by decide +kernel
    have seen : ['C','9'] ⊆ z13 ++ z32 := by decide +kernel
    intro c m
    exact ⟨spaces f (List.mem_map.mpr ⟨_,sub m,rfl⟩),Window.available f.key.2.2.2.1 _ (seen m)⟩
  have c := t 'C' (by decide +kernel)
  have g := t '9' (by decide +kernel)
  have same : ∀ d ∈ pairs, small pad (atPos (z32.map k) d.1) = large pad (atPos (z32.map k) d.1) :=
    fun d m => Nat.add_left_cancel ((a d m).trans (b d m).symm)
  exact ⟨l _ c.1 (same (0,25) (by decide +kernel)) c.2,l _ g.1 (same (1,31) (by decide +kernel)) g.2⟩

end Zodiac.Sections
