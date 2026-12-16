import Zodiac.Retention.Rule
import Zodiac.Window.Counts

namespace Zodiac.Retention

open Rotation Runs Window Overlap

set_option maxRecDepth 32768
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 2048

variable {α : Type} [DecidableEq α] {f : Key α} {k : Key Char} {p : SizeProfile}
variable {x y z t w : Word} {a b c : Char} {i j n : Nat} {pad extend : Bool}

open Counting

def longest := "AENz0KM[M".toList

def possible (pad extend : Bool) (x : Word) :=
  ∃ k, witness k extend x ∧ fits k (small pad) ∧ fits k (large pad) ∧ both longest k pad

def choices (pad : Bool) (s : Tones) := openChoice pad s && s.getD 6 .last == .single

def Survivors : Prop :=
  Size (possible false false) 49337568 ∧ Size (possible false true) 20318256 ∧
    Size (possible true false) 341288640 ∧ Size (possible true true) 108591840

theorem retained : longest.Sublist z13 := by decide +kernel

theorem unit (pad : Bool) (a : Char) (m : a ∈ Partial.alphabet) :
    tint pad a = .single ↔ small pad a = 1 ∧ large pad a = 1 :=
  (by decide +kernel :
    ∀ b : Bool, ∀ c ∈ Partial.alphabet,
      tint b c = .single ↔ small b c = 1 ∧ large b c = 1) pad a m

theorem atMarker (h : witness k extend x) (u : fits k (small pad)) (v : fits k (large pad)) :
    both longest k pad ↔ tint pad (x.getD 7 ' ') = .single := by
  rw [rule k extend pad h.2.1 h.2.2.1 u v longest (fun c => retained.count_le c), ← h.2.2.2]
  have m : k 'M' ∈ Partial.alphabet := h.1 'M' (by decide)
  have a : limited longest := by unfold limited; decide
  have b : 1 < longest.count 'M' := by decide
  change _ ↔ tint pad (k 'M') = .single
  rw [unit _ _ m]
  exact ⟨fun p => p.2 b,fun p => ⟨a,fun _ => p⟩⟩

theorem refineMarker : possible pad extend x ↔ fixed pad extend x ∧ tint pad (x.getD 7 ' ') = .single := by
  constructor
  · rintro ⟨g,h,u,v,ok⟩
    exact ⟨⟨g,h,u,v⟩,(atMarker h u v).mp ok⟩
  rintro ⟨⟨g,h,u,v⟩,t⟩
  exact ⟨g,h,u,v,(atMarker h u v).mpr t⟩

theorem total (pad extend : Bool) : Size (possible pad extend) (amount pad extend (choices pad)) := by
  apply literalCount pad extend _ (fun _ h => fromFixed (refineMarker.mp h).1)
  intro s v b hv
  have m : tint pad ((literal v).getD 7 ' ') = s.getD 6 .last := by
    rw [← hv.2.2]
    obtain ⟨g,rfl⟩ := label b.1
    rfl
  rw [refineMarker,fixedIff hv b.1,hasHead hv,m]
  simp [b,choices,openChoice]

theorem survivors : Survivors := by
  refine ⟨?_,?_,?_,?_⟩
  · have h := total false false
    have eq : amount false false (choices false) = 49337568 := by decide +kernel
    rwa [eq] at h
  · have h := total false true
    have eq : amount false true (choices false) = 20318256 := by decide +kernel
    rwa [eq] at h
  · have h := total true false
    have eq : amount true false (choices true) = 341288640 := by decide +kernel
    rwa [eq] at h
  · have h := total true true
    have eq : amount true true (choices true) = 108591840 := by decide +kernel
    rwa [eq] at h

theorem nine : Nine := by
  obtain ⟨u,g,h,v,_,r⟩ := (nonzero survivors.2.1).mp (by decide)
  exact ⟨longest,retained,by decide,g,h.1,h.2.1,h.2.2.1,need r.1⟩

end Zodiac.Retention
