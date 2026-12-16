import Zodiac.Outside.Statements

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

inductive Fills : Word → Word → Prop
  | nil : Fills [] []
  | cons {c d : Char} {p x : Word} (e : c = ' ' ∨ c = d) (t : Fills p x) : Fills (c::p) (d::x)

theorem identical (w : Word) : Fills w w := by
  induction w with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (.inr rfl) ih

theorem sizes (h : Fills p x) : p.length = x.length := by
  induction h <;> simp_all only [List.length_nil,List.length_cons]

theorem cut (h : Fills p (u ++ v)) : ∃ s r : Word, p = s ++ r ∧ Fills s u ∧ Fills r v := by
  induction u generalizing p with
  | nil => exact ⟨[],p,rfl,.nil,h⟩
  | cons c u ih =>
    rw [List.cons_append] at h
    cases h with
    | cons e t =>
      obtain ⟨s,r,rfl,g,m⟩ := ih t
      exact ⟨_::s,r,rfl,.cons e g,m⟩

theorem invert (h : Near x y) : Near y x := by
  induction h with
  | done => exact .done
  | keep c _ ih => exact .keep c ih
  | replace a b u => exact .replace b a u
  | «omit» c t => exact .add c t
  | add c t => exact .omit c t
  | reverse a b t => exact .reverse b a t

theorem shift (h : Near x y) (s : Fills p x) : ∃ q ∈ edits p, Fills q y := by
  induction h generalizing p with
  | done => cases s; exact ⟨[],by decide +kernel,.nil⟩
  | keep c _ ih =>
    cases s with
    | @cons d _ _ _ e t =>
      obtain ⟨q,m,g⟩ := ih t
      refine ⟨d::q,?_,.cons e g⟩
      rw [edits]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩)
  | replace =>
    cases s with
    | @cons _ _ p _ _ g => exact ⟨' '::p,by simp [edits],.cons (.inl rfl) g⟩
  | «omit» =>
    cases s with
    | cons _ g => exact ⟨_,by simp [edits],g⟩
  | add =>
    exact ⟨' '::p,by cases p <;> simp [edits],.cons (.inl rfl) s⟩
  | reverse =>
    cases s with
    | @cons c _ _ _ e t =>
      cases t with
      | @cons d _ p _ f g => exact ⟨d::c::p,by simp [edits,Forward.flip],.cons f (.cons e g)⟩

def possibleO (a : Char) := a == 'O' || a == ' '

def overlap : Nat → Word → Word → Bool
  | n, [], [] => n == 0
  | n, c::p, d::q =>
    (c == d || c == ' ' || d == ' ') &&
    overlap (if possibleO c && possibleO d then n-1 else n) p q
  | _, _, _ => false

theorem together (f : Fills p x) (g : Fills q x) (count : n ≤ x.count 'O') :
    overlap n p q = true := by
  induction f generalizing n q with
  | nil =>
    cases g
    simp [overlap] at count ⊢
    exact count
  | @cons c e p x f t ih =>
    cases g with
    | @cons d _ q _ g h =>
      rw [overlap,Bool.and_eq_true]
      refine ⟨by rcases f with rfl|rfl <;> rcases g with rfl|rfl <;> simp,ih h ?_⟩
      rw [List.count_cons] at count
      by_cases z : e = 'O'
      · subst e
        have cp : possibleO c = true := by rcases f with rfl|rfl <;> decide +kernel
        have dp : possibleO d = true := by rcases g with rfl|rfl <;> decide +kernel
        simp only [cp,dp,Bool.true_and,ite_true,beq_self_eq_true] at count ⊢
        omega
      simp [z] at count
      split <;> omega

end Zodiac.Outside
