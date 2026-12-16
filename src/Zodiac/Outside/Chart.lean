import Zodiac.Outside.Mask

namespace Zodiac.Outside

open Rotation Runs Window Inverse
open Conjunction (begins target)
open Attestation (present lexicon first second)
open Forward (Near edits clean)

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend two : Bool} {p q u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char} {ws vs ls rs : List Word}

def starts : Word → Word → Bool
  | _, [] => true
  | [], _::_ => false
  | c::p, a::x => (c == ' ' || c == a) && starts p x

theorem started (h : Fills p x) (q : Word) : starts (p ++ q) x = true := by
  induction h with
  | nil => cases q <;> rfl
  | cons e _ ih =>
    rw [List.cons_append,starts,ih]
    rcases e with rfl|rfl <;> simp

def available (p : Word) := lexicon.filter (starts p)

def chart : Word → List (List Word)
  | [] => [[[]]]
  | c::p =>
    let t := chart p
    let here := (available (c::p)).flatMap (fun w =>
      (t.getD (w.length-1) []).map (w ++ ·))
    here::t

def parse (p : Word) := (chart p).getD 0 []

theorem row (p q : Word) : (chart (p ++ q)).getD p.length [] = parse q := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    rw [List.cons_append,List.length_cons,chart]
    exact ih

theorem enumerate (h : Fills p ws.flatten) (m : ws ⊆ lexicon) : ws.flatten ∈ parse p := by
  induction ws generalizing p with
  | nil =>
    rw [List.flatten_nil] at h
    cases h
    exact List.mem_cons_self
  | cons w ws ih =>
    rw [List.flatten_cons] at h ⊢
    obtain ⟨wmem,tail⟩ := List.cons_subset.mp m
    obtain ⟨s,r,rfl,a,b⟩ := cut h
    have good : w ∈ available (s ++ r) := List.mem_filter.mpr ⟨wmem,started a _⟩
    have eq := sizes a
    cases s with
    | nil =>
      have ne := Attestation.nonemptyWords w wmem
      rw [List.length_nil] at eq
      omega
    | cons d s =>
      rw [List.length_cons] at eq
      change w ++ ws.flatten ∈ (available ((d::s) ++ r)).flatMap (fun v =>
        ((chart (s ++ r)).getD (v.length-1) []).map (v ++ ·))
      refine List.mem_flatMap.mpr ⟨w,good,?_⟩
      rw [← eq,Nat.add_sub_cancel,row]
      exact List.mem_map.mpr ⟨_,ih b tail,rfl⟩

theorem exactParse (h : Fills p x) (e : exact x) : x ∈ parse p := by
  obtain ⟨vs,m,rfl⟩ := e
  exact enumerate h m

def nearO (p q : Word) := (parse q).any (fun w => (edits w).any (overlap 3 p))

theorem relaxedParse (h : Fills p x) (c : x.count 'O' = 3) (e : relaxed x) :
    (edits p).any (nearO p) = true := by
  obtain ⟨vs,m,g⟩ := e
  obtain ⟨q,n,u⟩ := shift g h
  obtain ⟨r,d,v⟩ := shift (invert g) (identical vs.flatten)
  exact List.any_eq_true.mpr ⟨q,n,List.any_eq_true.mpr
    ⟨_,enumerate u m,List.any_eq_true.mpr ⟨r,d,together h v (Nat.le_of_eq c.symm)⟩⟩⟩

end Zodiac.Outside
