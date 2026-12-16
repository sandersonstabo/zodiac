import Zodiac.Correction.Glyphs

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

def ready (v w : Word) := ∃ k, Runs.alphabetic k ∧ v.map k = w ∧ ∀ x ∈ Survivor.readings, joint x v k

def exchange (b a : Char) := if a = '~' then b else if a = b then '~' else a

theorem undo (b a : Char) : exchange b (exchange b a) = a := by unfold exchange;grind

theorem recover (b : Char) (v : Word) : (v.map (exchange b)).map (exchange b) = v := by
  induction v with
  | nil => rfl
  | cons a v ih => simp only [List.map_cons,undo,ih]

theorem distinctSigns (b : Char) (h : v.Nodup) : (v.map (exchange b)).Nodup := by
  induction v with
  | nil => exact .nil
  | cons a v ih =>
    obtain ⟨d,g⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨fun c => ?_,ih g⟩
    obtain ⟨x,r,p⟩ := List.mem_map.mp c
    have q := congrArg (exchange b) p
    rw [undo,undo] at q
    exact d (q ▸ r)

theorem fragment (b : Char) (r : Fragment u v) :
    Fragment (u.map (exchange b)) (v.map (exchange b)) := by
  obtain ⟨n,d⟩ := r
  exact ⟨n,by simpa [copies,List.map_flatten] using List.IsInfix.map (exchange b) d⟩

theorem restrictMap (b a : Char) (v : Word) (k : Key Char) :
    project (k ∘ exchange b) a (v.map (exchange b)) = (project k a v).map (exchange b) := by
  rw [project,project,List.filter_map]
  simp [Function.comp_def,undo]

theorem swapSigns (b : Char) (h : joint x v k) :
    joint (x.map (exchange b)) (v.map (exchange b)) (k ∘ exchange b) := by
  intro a
  rw [restrictMap,restrictMap]
  obtain ⟨y,d,r,s⟩ := h a
  exact ⟨_,distinctSigns b d,fragment b r,fragment b s⟩

theorem stable (h : unknown b) (m : a ∈ z13 ++ z32) : exchange b a = a := by
  have no : unknown '~' := by unfold unknown;decide +kernel
  have n : a ≠ '~' := fun e => no (e ▸ m)
  have d : a ≠ b := fun e => h (e ▸ m)
  simp [exchange,n,d]

theorem stableList (h : unknown b) (m : v ⊆ z13 ++ z32) : v.map (exchange b) = v := by
  calc
    _ = v.map id := List.map_congr_left fun _ c => stable h (m c)
    _ = v := List.map_id _

theorem fresh (d : unknown b) (r : ready (Survivor.tape.set i '~') w) :
    ready (Survivor.tape.set i b) w := by
  have f : (Survivor.tape.set i '~').map (exchange b) = Survivor.tape.set i b := by
    rw [List.map_set,stableList d (by decide +kernel)]
    simp [exchange]
  obtain ⟨k,t,l,u⟩ := r
  refine ⟨k ∘ exchange b,?_,?_,?_⟩
  · intro c m
    simp only [Function.comp_apply,stable d m]
    exact t _ m
  · rw [← f,← List.map_map (f:=exchange b) (g:=k),recover]
    exact l
  intro x m
  have y : x ⊆ z13 ++ z32 := (by decide +kernel : ∀ x ∈ Survivor.readings, x ⊆ z13 ++ z32) x m
  have e := swapSigns b (u _ m)
  rwa [stableList d y,f] at e

end Zodiac.Correction
