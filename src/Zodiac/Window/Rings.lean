import Zodiac.Window.Family

namespace Zodiac.Window

open Rotation Runs Counting

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {x v : Word}

def mainRing (pair : Bool) (n : Nat) :=
  let head := if pair then "C9A".toList else "CA".toList
  retain (head ++ "J|#R".toList.take (n-head.length)) z32.eraseDups

def leftOvers (pair : Bool) :=
  if pair then "C9J|#R".toList else "CJ|#R".toList

def extras (round : Bool) := if round then "M[".toList else "EzM[".toList
def firstSet (round : Bool) := if round then 6 else 4
def mark (round : Bool) := if round then 'O' else '9'
def corner (round : Bool) := if round then "kf8".toList else "TGX".toList
def side (round : Bool) := mark round :: corner round

def sideRing (round : Bool) (n : Nat) (badge : Word) :=
  retain (mark round :: (badge ++ (corner round).take (n-badge.length-1))) z32.eraseDups

def tags (round : Bool) := [] :: (extras round).map fun s => [s]

def layout (g : Word) (n : Nat) (extend : Bool) (hit pocket : Word) :=
  completePath g ∧ g.length = n ∧ (∀ s ∈ anchor extend, s ∈ g ↔ s ∈ hit) ∧
   (∀ c ∈ g, c ∉ anchor extend → c ∈ pocket)

instance (g : Word) (n : Nat) (e : Bool) (u v : Word) : Decidable (layout g n e u v) := by
  unfold layout
  infer_instance

theorem ring (pair extend : Bool) (n : Nat) (ne : 2 ≤ n) (hi : n ≤ 7) (longer : if pair then 3 ≤ n else n ≤ 4) :
    layout (mainRing pair n) n extend ['A'] (leftOvers pair) ∧
    'C' ∈ mainRing pair n ∧ (pair → '9' ∈ mainRing pair n) := by
  have all : ∀ q ∈ [false,true], ∀ e ∈ [false,true], ∀ j ∈ List.range 8,
      2 ≤ j → (if q then 3 ≤ j else j ≤ 4) →
      layout (mainRing q j) j e ['A'] (leftOvers q) ∧
      'C' ∈ mainRing q j ∧ (q → '9' ∈ mainRing q j) := by decide +kernel
  have both (b : Bool) : b ∈ [false,true] := by cases b <;> decide +kernel
  exact all pair (both pair) extend (both extend) n (List.mem_range.mpr (by omega)) ne longer

theorem edge (round extend : Bool) (n : Nat) (data : Word) (hd : data ∈ tags round)
    (sizes : (n = 1 ∧ data = []) ∨ n = 3 ∨ n = 4) :
    layout (sideRing round n data) n extend data (side round) ∧ mark round ∈ sideRing round n data := by
  have all : ∀ q ∈ [false,true], ∀ e ∈ [false,true], ∀ s ∈ tags q, ∀ j ∈ [1,3,4],
      (j = 1 → s = []) →
      layout (sideRing q j s) j e s (side q) ∧ mark q ∈ sideRing q j s := by decide +kernel
  have both (b : Bool) : b ∈ [false,true] := by cases b <;> decide +kernel
  apply all round (both round) extend (both extend) _ hd _ (by simp; grind)
  grind

theorem apart (t : Bool) : (∀ c ∈ leftOvers t, c ∉ side true) ∧
    (∀ c ∈ leftOvers false, c ∉ side false) ∧ (∀ c ∈ side true, c ∉ side false) := by
  cases t <;> decide +kernel

theorem tagsOf (k : Key Char) (s : simple k) (round : Bool) (a : Char) :
    project k a (extras round) ∈ tags round := by
  have nd := (by cases round <;> decide +kernel : (extras round).Nodup).sublist
    (List.filter_sublist (p := fun c => decide (k c = a)))
  have sub : extras round ⊆ z13 := by cases round <;> decide +kernel
  generalize eq : project k a (extras round) = w
  have all (c : Char) (hc : c ∈ w) : c ∈ extras round ∧ k c = a := by
    rw [← eq] at hc
    exact ⟨(List.mem_filter.mp hc).1,of_decide_eq_true (List.mem_filter.mp hc).2⟩
  change (project k a (extras round)).Nodup at nd
  rw [eq] at nd
  cases w with
  | nil => exact .head _
  | cons x xs =>
    have hx := all x (by simp)
    cases xs with
    | nil => exact .tail _ (List.mem_map.mpr ⟨x,hx.1,rfl⟩)
    | cons y ys =>
      have hy := all y (by simp)
      have ne := s x (sub hx.1) y (sub hy.1) (hx.2.trans hy.2.symm)
      exact ((List.nodup_cons.mp nd).1 (by simp [ne])).elim

end Zodiac.Window
