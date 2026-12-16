import Zodiac.Correction.Classification

namespace Zodiac.Correction

open Rotation Overlap Transfer
open Inverse (atPos)
open Forward (Near fill change clean edits)
open Local (menu joins text headText)
open Grammar (Expr)

set_option maxRecDepth 32768
set_option maxHeartbeats 120000000
set_option synthInstance.maxSize 4096

variable {w u v t x y z : Word} {a b c : Char} {k : Key Char} {i j n : Nat} {d : Bool}
variable {q r : Expr} {s : String} {p : Slot} {g : Record}
variable {act : Action} {b₀ : Char}

def crossing (i j : Nat) := 10 ≤ i ∧ i < 21 ∧ 21 ≤ j ∧ j < 29

def fits (u w : Word) :=
  ∃ v k, Runs.alphabetic k ∧ v.map k = w ∧ ∀ x ∈ Survivor.readings, admits u v x k

def permits (u w : Word) :=
  ∃ v k, v.map k = w ∧ ∃ x ∈ Survivor.readings, admits u v x k

def outcome (i j : Nat) (w : Word) :=
  (j < 4 ∧ w ∈ [seventyTwo,seventyFour,reduced]) ∨ (crossing i j ∧ w = ninety)

def Geometry : Prop := ∀ i j, i < j → j < 34 → ∀ w,
  (permits (Flips.projected i j) w ↔ outcome i j w) ∧
  (fits (Flips.projected i j) w ↔ outcome i j w)

def proposed : List (Nat × Nat) := [(32,33),(17,33),(17,18)]

def Primary : Prop := ∀ p ∈ proposed, ∀ w, ¬ permits (Flips.projected p.1 p.2) w

def geometry (i j : Nat) := i < j →
  (Flips.projected i j ∈ alternatives ↔ crossing i j) ∧
  (j < 4 ∨ crossing i j → (Flips.order i j)[5]? = some 5 ∧ (Flips.order i j)[13]? = some 13)

instance (i j : Nat) : Decidable (crossing i j) := by unfold crossing;infer_instance
instance (i j : Nat) : Decidable (geometry i j) := by unfold geometry;infer_instance

theorem shapes : ∀ i ∈ List.range 34, ∀ j ∈ List.range 34, geometry i j := by
  decide +kernel

theorem other (l : i < j) (n : j < 34) : Flips.projected i j ∈ alternatives ↔ crossing i j :=
  (shapes i (List.mem_range.mpr (by omega)) j (List.mem_range.mpr n) l).1

theorem fromWeak (l : i < j) (n : j < 34) (r : permits (Flips.projected i j) w) : outcome i j w := by
  obtain ⟨v,k,rfl,x,s,h⟩ := r
  rcases necessary _ _ l n _ s _ _ h with ⟨t,e⟩|⟨t,e,_⟩
  · refine .inl ⟨(included l n).2.mp t,?_⟩
    rcases e with ⟨w,_⟩|⟨w,_⟩|⟨w,_⟩ <;> simp [w]
  exact .inr ⟨(other l n).mp t,e⟩

theorem fromAnswer (r : answer u v w) : fits u w := by
  obtain ⟨_,_,_,_,_,k,t,p,d⟩ := sufficient _ _ _ r
  exact ⟨v,k,t,p,d⟩

theorem fromOutcome (l : i < j) (n : j < 34) (r : outcome i j w) : fits (Flips.projected i j) w := by
  rcases r with ⟨d,f⟩|⟨d,rfl⟩
  · rw [(included l n).2.mpr d]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at f
    have m : named "VK" 'V' := .inl (by decide)
    rcases f with rfl|rfl|rfl
    · exact fromAnswer (v:=Survivor.tape.set 5 'V') (.inl ⟨rfl,.inr (.inl ⟨rfl,.inl ⟨_,m,rfl⟩⟩)⟩)
    · exact fromAnswer (v:=Survivor.tape.set 5 'V') (.inl ⟨rfl,.inr (.inr ⟨rfl,.inl ⟨_,m,rfl⟩⟩)⟩)
    exact fromAnswer (v:=Survivor.tape.eraseIdx 13) (.inl ⟨rfl,.inl ⟨rfl,rfl⟩⟩)
  exact fromAnswer (v:=(Flips.projected i j).set 13 '|') (.inr ⟨(other l n).mpr d,rfl,rfl⟩)

theorem any (h : fits u w) : permits u w := by
  obtain ⟨v,k,_,e,t⟩ := h
  have m : z13 ∈ Survivor.readings := by decide +kernel
  exact ⟨v,k,e,z13,m,t _ m⟩

theorem classification : Geometry := by
  intro i j l n w
  exact ⟨⟨fromWeak l n,fun h => any (fromOutcome l n h)⟩,
    ⟨fun h => fromWeak l n (any h),fromOutcome l n⟩⟩

theorem primary : Primary := by
  intro p m w h
  have q : ∀ p ∈ proposed, p.1 < p.2 ∧ p.2 < 34 ∧ ¬p.2 < 4 ∧ ¬ crossing p.1 p.2 := by
    decide +kernel
  obtain ⟨l,n,c,t⟩ := q _ m
  rcases fromWeak l n h with e|e
  · exact c e.1
  exact t e.1

end Zodiac.Correction
