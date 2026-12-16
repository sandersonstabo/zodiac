import Zodiac.Sections.Slots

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

def swap (s : Word) : Slots → List Slots
  | [] => []
  | t::w => [t::s::w]

def masks : Slots → List Slots
  | [] => [[],[[]]]
  | s::w => w :: ([]::w) :: ([]::s::w) :: swap s w ++ (masks w).map (s::·)

theorem shift (h : Near x y) (s : Matches ls x) : ∃ q ∈ masks ls, Matches q y := by
  induction h generalizing ls with
  | done => cases s; exact ⟨[],by decide +kernel,.nil⟩
  | keep c _ ih =>
    cases s with
    | @cons d _ _ _ e t =>
      obtain ⟨q,m,g⟩ := ih t
      refine ⟨d::q,?_,.cons e g⟩
      rw [masks]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩)
  | replace =>
    cases s with
    | @cons _ _ p _ _ g => exact ⟨[]::p,by simp [masks],.cons (.inl rfl) g⟩
  | «omit» =>
    cases s with
    | cons _ g => exact ⟨_,by simp [masks],g⟩
  | add =>
    exact ⟨[]::ls,by cases ls <;> simp [masks],.cons (.inl rfl) s⟩
  | reverse =>
    cases s with
    | @cons c _ _ _ e t =>
      cases t with
      | @cons d _ p _ f g => exact ⟨d::c::p,by simp [masks,swap],.cons f (.cons e g)⟩

def possible (s : Word) (c : Char) : Word :=
  if c == ' ' then s else if s.contains c then [c] else []

def fill : Slots → Word → List Word
  | [],[] => [[]]
  | s::ls, c::w =>
    let letters := possible s c
    if letters.isEmpty then [] else
      let rest := fill ls w
      letters.flatMap fun b => rest.map (b::·)
  | _,_ => []

theorem filled (m : Matches ls x) (f : Outside.Fills w x) (ne : [] ∉ ls) :
    x ∈ fill ls w := by
  induction m generalizing w with
  | nil => cases f; exact .head _
  | @cons s a t u h r ih =>
    cases f with
    | @cons c _ p _ e f =>
      simp only [List.mem_cons,not_or] at ne
      have mem := h.resolve_left (Ne.symm ne.1)
      have yes : a ∈ possible s c := by
        rcases e with rfl|rfl
        · simpa [possible] using mem
        by_cases g : c = ' '
        · simpa [possible,g] using mem
        simp [possible,g,mem]
      have ok : (possible s c).isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem yes)
      rw [fill]
      simp only [ok,Bool.false_eq_true,ite_false]
      exact List.mem_flatMap.mpr ⟨_,yes,List.mem_map.mpr ⟨_,ih f ne.2,rfl⟩⟩

def originals (ls : Slots) (w : Word) := (edits w).flatMap (fill ls)

theorem projected (m : Matches ls x) (ne : [] ∉ ls) (e : Near x ws.flatten) (sup : ws ⊆ lexicon) :
    ∃ q ∈ masks ls, ws ∈ parse q ∧ x ∈ originals ls ws.flatten := by
  obtain ⟨q,g,t⟩ := shift e m
  obtain ⟨r,i,j⟩ := Outside.shift (Outside.invert e) (Outside.identical ws.flatten)
  exact ⟨_,g,collect t sup,List.mem_flatMap.mpr ⟨r,i,filled m j ne⟩⟩

def consistent (ls : Slots) (test : Word → Bool) (q : Slots) :=
  (parse q).all (fun ws => (originals ls ws.flatten).all test)

theorem conclude (m : Matches ls x) (ne : [] ∉ ls) (e : relaxed x) {test : Word → Bool}
    (all : (masks ls).all (consistent ls test) = true) : test x = true := by
  obtain ⟨ws,sup,t⟩ := e
  obtain ⟨q,g,n,r⟩ := projected m ne t sup
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp all _ g) _ n) _ r

end Zodiac.Sections
