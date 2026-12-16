import Zodiac.Correction.Rename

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

def examples : List Word := [
  "HTBDGJGCGNBHC".toList,"ODBIFJFWFYBOW".toList,"OSBIFHFWFYBOW".toList,
  "OSBIFJFWFYBOW".toList,"OSBIFTFWFYBOW".toList,"UDBICJCOCYBUO".toList,
  "UDBIJCJOJYBUO".toList,"UDBIJKJOJYBUO".toList,"UDBIJTJOJYBUO".toList,"UDCIBJBOBYCUO".toList]

def choose (v w t : Word) : Key Char :=
  fun c => if v.contains c then value v w c else value z13 t c

def certificate (v w t : Word) :=
  let k := choose v w t
  z13.map k = t ∧ v.map k = w ∧ (∀ a ∈ z13 ++ z32 ++ v, k a ∈ Partial.alphabet) ∧
  ∀ x ∈ Survivor.readings, ∀ a ∈ Partial.alphabet, Survivor.passes x v k a

instance (v w t : Word) : Decidable (certificate v w t) := by
  unfold certificate; dsimp only; infer_instance

def recorded (v w : Word) := ∃ t ∈ examples, certificate v w t

instance (v w : Word) : Decidable (recorded v w) := by unfold recorded;infer_instance

def allowed (w : Word) (i : Nat) (s : String) := ∀ b ∈ '~'::s.toList, recorded (Survivor.tape.set i b) w

instance (w : Word) (i : Nat) (s : String) : Decidable (allowed w i s) := by unfold allowed;infer_instance

set_option Elab.async false

theorem first : allowed seventyTwo 5 "VK" := by decide +kernel
theorem second : allowed seventyTwo 13 "jK" := by decide +kernel
theorem third : allowed seventyFour 5 "VK" := by decide +kernel
theorem fourth : allowed seventyFour 13 "N0K" := by decide +kernel
theorem fifth : recorded (Survivor.tape.eraseIdx 13) reduced := by decide +kernel
theorem sixth : ∀ u ∈ alternatives, recorded (u.set 13 '|') ninety := by decide +kernel

theorem confirmed (r : recorded v w) : ready v w := by
  obtain ⟨t,_,_,e,l,h⟩ := r
  let k := choose v w t
  refine ⟨k,fun c m => l c (List.mem_append_left _ m),e,?_⟩
  intro x m a
  by_cases d : a ∈ Partial.alphabet
  · obtain ⟨n,f,g⟩ := h x m a d
    exact ⟨_,n,⟨4,f⟩,⟨4,g⟩⟩
  have empty (y : Word) (s : y ⊆ z13 ++ z32 ++ v) : project k a y = [] := by
    rw [project,List.filter_eq_nil_iff]
    intro c f
    have ht : k c ≠ a := fun i => d (i ▸ l _ (s f))
    simp [ht]
  have sub : x ⊆ z13 ++ z32 :=
    (by decide +kernel : ∀ x ∈ Survivor.readings, x ⊆ z13 ++ z32) x m
  rw [empty x (fun _ f => List.mem_append_left _ (sub f)),empty v (fun _ f => List.mem_append_right _ f)]
  exact ⟨[],.nil,⟨0,List.nil_infix⟩,⟨0,List.nil_infix⟩⟩

theorem covers (m : named s b) (h : allowed w i s) : ready (Survivor.tape.set i b) w := by
  rcases m with e|e
  · exact confirmed (h _ (List.mem_cons_of_mem _ e))
  exact fresh e (confirmed (h _ (by simp)))

end Zodiac.Correction
