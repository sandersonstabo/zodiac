import Zodiac.Columns.Statements
import Zodiac.Misprint.Screen

namespace Zodiac.Columns

open Misprint Rotation

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

def copied := [2,3,5,7,9,10,15,17,20,22,23,27,28,29,31]

theorem onSource : positions source = copied := by decide +kernel

theorem observation : Observation := by
  unfold Observation carried
  rw [onSource]
  decide +kernel

def locked := "9J#kAMRGFVjELzW".toList

theorem same : carried = locked := by unfold carried;rw [onSource];decide +kernel

def errorAt (i : Nat) (c : Char) :=
  locked.contains (original i) && old (original i) != c

def clashes (p : Placement) := (glyphs p).countP (fun t => errorAt t.1 t.2)

def hit (t : Site) := errorAt t.1 t.2

def radians (n : Nat) := (write (13+n) "RADIANS".toList).countP hit
def inches (n : Nat) := (write (13+n) "INCHES".toList).countP hit

def angleBound (n : Nat) := if n = 13 then 1 else if n ≤ 4 then 3 else 2

def unitBound (n : Nat) :=
  if n = 7 ∨ n = 11 then 1 else if n ≥ 20 ∧ n ≠ 21 ∧ n ≠ 23 then 3 else 2

theorem lowerTable (p : Placement) (hp : layout p) :
    best p ≤ clashes p ∧ (best p = clashes p → tight p) := by
  have a : ∀ n ∈ List.range' 1 26, angleBound n ≤ radians n := by decide +kernel
  have b : ∀ n ∈ List.range' 1 27, unitBound n ≤ inches n := by decide +kernel
  have eq : clashes p = radians p.1 + inches p.2 := by
    unfold clashes
    rw [← spell,words,List.countP_append]
    rfl
  unfold layout at hp
  specialize a p.1 (List.mem_range'.mpr ⟨p.1-1,by omega,by omega⟩)
  specialize b p.2 (List.mem_range'.mpr ⟨p.2-1,by omega,by omega⟩)
  simp only [angleBound,unitBound] at a b
  simp only [best,tight,List.mem_cons,List.not_mem_nil,or_false,Prod.ext_iff]
  grind

theorem countMono {α : Type} (xs : List α) (f g : α → Bool)
    (h : ∀ x, f x = true → g x = true) : xs.countP f ≤ xs.countP g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons,List.countP_cons]
    have hx := h x
    split <;> split <;> grind

theorem bound {k : Key Char} (keep : Keeps k) (p : Placement) : clashes p ≤ score k p := by
  unfold score
  rw [spell]
  apply countMono
  intro t ht
  obtain ⟨m,bad⟩ := Bool.and_eq_true_iff.mp ht
  have mem : original t.1 ∈ carried := by rw [same];exact List.contains_iff_mem.mp m
  simp only [keep _ mem]
  exact bad

def attempt (p : Placement) : Key Char := fun c =>
  if c ∈ locked then old c
  else (((glyphs p).map (fun t => (original t.1,t.2))).lookup c).getD 'A'

theorem cost : Cost := by
  constructor
  · intro p hp k keep
    obtain ⟨small,eq⟩ := lowerTable p hp
    have le := bound keep p
    exact ⟨by omega,fun h => eq (by omega)⟩
  · have table : ∀ p ∈ [(13,7),(13,21),(13,23)], layout p ∧
        (∀ c ∈ z13 ++ z32, attempt p c ∈ "ABCDEFGHIJKLMNOPQRSTUVWXYZ".toList) ∧
        score (attempt p) p = best p := by decide +kernel
    intro p hp
    obtain ⟨lay,cap,eq⟩ := table _ hp
    refine ⟨lay,attempt p,?_,cap,eq⟩
    intro c hc
    rw [same] at hc
    simp [attempt,hc]

end Zodiac.Columns
