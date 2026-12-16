import Zodiac.Attestation.Lift
import Zodiac.Planting.Sums

namespace Zodiac.Attestation

open Rotation Runs Window Inverse
open Conjunction (short matchesKey)
open Forward (Near edits clean)

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend two : Bool} {p q u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char} {ws : List Word}

def low (two : Bool) : Word :=
  if two then "ABEFGIJKLMOPQRSTUVWXYZ".toList else "BEFGIJKLMNOPQRSTUVWXYZ".toList

def pool (two : Bool) (c : Char) : Word :=
  if c = 'A' then ['O']
  else if c = 'M' then [if two then 'R' else 'N']
  else if two && c == '[' then ['W']
  else if c = 'N' ∨ c = '0' then "EILNORST".toList
  else low two

def covers (two : Bool) (k : Key Char) := ∀ c ∈ signs, k c ∈ pool two c

theorem wide (pad : Bool) : ∀ f ∈ Conjunction.menu pad, Conjunction.common pad f ⊆ low f.isSome ∧
    Conjunction.doubles f ⊆ "EILNORST".toList := by
  cases pad <;> decide +kernel

theorem covered (m : form ∈ Conjunction.menu pad) (h : matchesKey pad extend form k) :
    covers form.isSome k := by
  obtain ⟨g,r⟩ := wide pad form m
  have all := List.Subset.trans h.1.2.2.1 g
  have top := List.Subset.trans h.1.2.2.2 r
  have f := h.2
  cases extend <;> simp only [Conjunction.mapped,leadingCount,ite_true,ite_false,
      Bool.false_eq_true,List.take_succ_cons,List.take_zero,List.cons_subset,
      List.nil_subset,and_true] at all top <;>
    intro c hc <;> cases form <;>
    simp only [Conjunction.fixedLetters] at f <;>
    change c ∈ ['A','N','0','K','E','z','M','['] at hc <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc <;>
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pool,Option.isSome_some,Option.isSome_none] <;> grind

def safe (p : Word) := ∀ c ∈ p, c = ' ' ∨ c ∈ signs

theorem safeMasks : ∀ p ∈ edits z13, safe p := by
  unfold safe
  decide +kernel

theorem safeHead (s : safe (c::p)) : (c = ' ' ∨ c ∈ signs) ∧ safe p :=
  ⟨s _ List.mem_cons_self,fun _ m => s _ (List.mem_cons_of_mem _ m)⟩

def parallel (c a : Char) : Word → Word → Bool
  | _, [] => true
  | [], _::_ => false
  | d::p,b::w =>
    (c == ' ' || d == ' ' || ((c == d) == (a == b))) && parallel c a p w

def accepts (two : Bool) : Word → Word → Bool
  | _, [] => true
  | [], _::_ => false
  | c::p, a::w =>
    (c == ' ' || (pool two c).contains a) &&
      parallel c a p w && accepts two p w

theorem pairs (nd : (signs.map k).Nodup) (c b : Char) (m : c = ' ' ∨ c ∈ signs)
    (s : safe p) (f : w = p.map (extra k b)) :
    parallel c (extra k b c) (p ++ q) w = true := by
  subst w
  induction p with
  | nil => cases q <;> rfl
  | cons d p ih =>
    obtain ⟨hm,t⟩ := safeHead s
    simp only [List.cons_append,List.map_cons,parallel,ih t,Bool.and_true]
    rcases m with rfl|cm
    · simp
    rcases hm with rfl|dm
    · simp
    have cp : c ≠ ' ' := fun h => (by decide +kernel : ' ' ∉ signs) (h ▸ cm)
    have dp : d ≠ ' ' := fun h => (by decide +kernel : ' ' ∉ signs) (h ▸ dm)
    by_cases e : c = d
    · simp [e]
    have ne : k c ≠ k d := fun g => e (Planting.injection nd cm dm g)
    simp [extra,cp,dp,beq_eq_false_iff_ne.mpr e,beq_eq_false_iff_ne.mpr ne]

theorem goodPrefix (nd : (signs.map k).Nodup) (f : covers two k)
    (s : safe p) (b : Char) (q : Word) :
    accepts two (p ++ q) (p.map (extra k b)) = true := by
  induction p with
  | nil => cases q <;> rfl
  | cons c p ih =>
    obtain ⟨m,t⟩ := safeHead s
    simp only [List.cons_append,List.map_cons,accepts,pairs nd c b m t rfl,ih t,Bool.and_true]
    rcases m with rfl|cm
    · simp
    have cp : c ≠ ' ' := fun h => (by decide +kernel : ' ' ∉ signs) (h ▸ cm)
    simp [extra,cp,f c cm]

end Zodiac.Attestation
