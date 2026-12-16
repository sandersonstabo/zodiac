import Zodiac.Sections.Statements

namespace Zodiac.Sections

open Rotation Runs Window Inverse
open Conjunction (begins target)
open Attestation (utterance lexicon second)
open Outside (beginning ending exact relaxed)
open Unlink (pair joint third fourth links free)
open Forward (Near edits clean)

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend two : Bool} {p q u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char} {ws vs ls rs : List Word}

abbrev Slots := List Word

inductive Matches : Slots → Word → Prop
  | nil : Matches [] []
  | cons {s : Word} {c : Char} {t : Slots} {w : Word}
      (m : s = [] ∨ c ∈ s) (r : Matches t w) : Matches (s::t) (c::w)

theorem length (m : Matches ls w) : ls.length = w.length := by
  induction m <;> simp_all only [List.length_nil,List.length_cons]

theorem cut (m : Matches ls (u ++ v)) :
    ∃ a b, ls = a ++ b ∧ Matches a u ∧ Matches b v := by
  induction u generalizing ls with
  | nil => exact ⟨[],ls,rfl,.nil,m⟩
  | cons c u ih =>
    cases m with
    | @cons s _ t _ h r =>
      obtain ⟨a,b,e,l,g⟩ := ih r
      exact ⟨s::a,b,by rw [e]; rfl,.cons h l,g⟩

def accepts : Slots → Word → Bool
  | _, [] => true
  | [], _::_ => false
  | s::ls,c::w => (s.isEmpty || s.contains c) && accepts ls w

theorem acceptsPart (m : Matches ls x) (rs : Slots) : accepts (ls ++ rs) x = true := by
  induction m with
  | nil => cases rs <;> rfl
  | cons h _ ih =>
    rw [List.cons_append,accepts,ih]
    rcases h with rfl|h <;> simp [*]

def available (ls : Slots) := lexicon.filter (accepts ls)

def chart : Slots → List (List (List Word))
  | [] => [[[]]]
  | s::ls =>
    let t := chart ls
    let here := (available (s::ls)).flatMap (fun w =>
      (t.getD (w.length-1) []).map (w :: ·))
    here::t

def parse (ls : Slots) := (chart ls).getD 0 []

theorem row (ls rs : Slots) : (chart (ls ++ rs)).getD ls.length [] = parse rs := by
  induction ls with
  | nil => rfl
  | cons s ls ih =>
    rw [List.cons_append,List.length_cons,chart]
    exact ih

theorem collect (m : Matches ls ws.flatten) (h : ws ⊆ lexicon) : ws ∈ parse ls := by
  induction ws generalizing ls with
  | nil =>
    rw [List.flatten_nil] at m
    cases m
    exact List.mem_cons_self
  | cons w ws ih =>
    rw [List.flatten_cons] at m
    obtain ⟨hw,t⟩ := List.cons_subset.mp h
    obtain ⟨a,b,rfl,l,r⟩ := cut m
    have good : w ∈ available (a ++ b) := List.mem_filter.mpr ⟨hw,acceptsPart l _⟩
    have eq := length l
    cases a with
    | nil =>
      have ne := Attestation.nonemptyWords w hw
      rw [List.length_nil] at eq
      omega
    | cons s a =>
      rw [List.length_cons] at eq
      change w :: ws ∈ (available ((s::a) ++ b)).flatMap (fun v =>
        ((chart (a ++ b)).getD (v.length-1) []).map (v :: ·))
      refine List.mem_flatMap.mpr ⟨w,good,?_⟩
      rw [← eq,Nat.add_sub_cancel,row]
      exact List.mem_map.mpr ⟨_,ih r t,rfl⟩

theorem words (m : Matches ls x) (e : exact x) : ∃ ws ∈ parse ls, ws.flatten = x := by
  obtain ⟨ws,h,rfl⟩ := e
  exact ⟨ws,collect m h,rfl⟩

end Zodiac.Sections
