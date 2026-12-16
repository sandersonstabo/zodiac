import Zodiac.Attestation.Check
import Zodiac.Attestation.Examples

namespace Zodiac.Attestation

open Rotation Runs Window Inverse
open Conjunction (short matchesKey)
open Forward (Near edits clean)

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend two : Bool} {p q u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char} {ws : List Word}

theorem computed (m : p ∈ edits z13) : parse two p = target two p := by
  have listed : ∀ q ∈ edits z13, ∃ j ∈ List.range 14, q ∈ masks j := by decide +kernel
  obtain ⟨j,lt,h⟩ := listed p m
  have all : batch two j = true := by
    cases two
    · exact plain j (List.mem_range.mp lt)
    exact other j (List.mem_range.mp lt)
  have e := List.all_eq_true.mp all p h
  exact eq_of_beq e

def restore (w : Word) := w.set 7 (atPos w 12)

theorem replace (k : Key Char) (b : Char) : restore (gap.map (extra k b)) = z13.map k := rfl

theorem choices (m : p ∈ edits z13) (h : ws ∈ parse form.isSome p) :
    form = none ∧ p = gap ∧ ws ∈ triples := by
  rw [computed m] at h
  cases form with
  | none =>
    by_cases eq : p = gap
    · exact ⟨rfl,eq,by simpa [target,eq] using h⟩
    simp [target,beq_eq_false_iff_ne.mpr eq] at h
  | some c => simp [target] at h

theorem inside : ∀ ws ∈ triples, (ws,restore ws.flatten) ∈ answers := by decide +kernel

theorem classification : Classification := by
  intro pad extend form m ws x
  constructor
  · intro g
    obtain ⟨k,_,rfl,p,s,h,b,e⟩ := picked g m
    obtain ⟨rfl,rfl,t⟩ := choices s h
    have a := inside ws t
    rw [e,replace] at a
    exact ⟨rfl,a⟩
  rintro ⟨rfl,h⟩
  exact realize pad extend h

theorem readings : Readings := by
  intro pad extend form m x
  constructor
  · rintro ⟨ws,f⟩
    obtain ⟨rfl,a⟩ := (classification _ _ _ m _ _).mp f
    simp only [answers,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at a
    exact ⟨rfl,by grind⟩
  rintro ⟨rfl,rfl|rfl⟩
  · exact ⟨text "LEFT".toList,realize _ _ (by decide +kernel)⟩
  exact ⟨text "REST".toList,realize _ _ (by decide +kernel)⟩

def difference (v : List Word × Word) := v.2 ≠ v.1.flatten ∧
    ∃ c ∈ "LRW".toList, v.2.set 7 c = v.1.flatten ∧ atPos v.2 7 = 'N'

theorem change : Change := by
  have all : ∀ v ∈ answers, difference v := by unfold difference; decide +kernel
  intro pad extend form m ws x h
  exact all (ws,x) ((classification _ _ _ m _ _).mp h).2

end Zodiac.Attestation
