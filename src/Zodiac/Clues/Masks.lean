import Zodiac.Clues.Statements
import Zodiac.Alphabet.Restriction

namespace Zodiac.Clues

open Rotation Alphabet

abbrev Mark := Char × Char
abbrev Mask := List Mark

def Matches (k : Key Char) (a : Mask) : Prop := ∀ p ∈ a, k p.1 = p.2

def place (a b : Word) (i g : Nat) : Mask :=
  (z32.drop i).zip a ++ (z32.drop (i + a.length + g)).zip b

def placements (a b : Word) :=
  (List.range 20).flatMap fun i => (List.range (20-i)).map (place a b i)

theorem placed (k : Key Char) (s : Word) (i : Nat)
    (h : ((z32.map k).drop i).take s.length = s) :
    Matches k ((z32.drop i).zip s) := by
  rw [← List.map_drop, ← List.map_take] at h
  let xs := (z32.drop i).take s.length
  have step (ys : Word) : Matches k (ys.zip (ys.map k)) := by
    induction ys with
    | nil => simp [Matches]
    | cons c ys ih =>
      simp only [Matches, List.map_cons, List.zip_cons_cons, List.forall_mem_cons]
      exact ⟨trivial, ih⟩
  have eq : (z32.drop i).zip s = xs.zip s := by
    have zip_take (t b : Word) : t.zip b = (t.take b.length).zip b := by
      induction b generalizing t with
      | nil => simp
      | cons a b ih =>
        cases t with
        | nil => simp
        | cons c t => simp [ih t]
    exact zip_take _ _
  rw [eq]
  have good := step xs
  change xs.map k = s at h
  rwa [h] at good

theorem covers {k : Key Char} {a b : Word} (length : a.length + b.length = 13) (u : Units k a b) :
    ∃ m ∈ placements a b, Matches k m := by
  obtain ⟨i,g,size,l,r⟩ := u
  have n : z32.length = 32 := by decide +kernel
  refine ⟨place a b i g, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega),
    List.mem_map_of_mem (List.mem_range.mpr (by omega))⟩, ?_⟩
  intro p hp
  exact (List.mem_append.mp hp).elim (placed k a i l p) (placed k b _ r p)

def allowed (p q : Mark) : Prop :=
  if p.2 = q.2 then NoDouble [p.1,q.1] else p.1 ≠ q.1

instance (p q : Mark) : Decidable (allowed p q) := by unfold allowed; infer_instance

def admissible (m : Mask) : Prop := ∀ p ∈ m, ∀ q ∈ m, allowed p q

instance (m : Mask) : Decidable (admissible m) := by unfold admissible; infer_instance

def viable (m : Mask) (c v : Char) : Prop :=
  (∀ p ∈ m, allowed (c,v) p) ∧ (c = 'N' → ('[',v) ∈ m → ('z',v) ∉ m)

instance (m : Mask) (c v : Char) : Decidable (viable m c v) := by unfold viable; infer_instance

def exclusion (m : Mask) (rules : List (Char × Word)) : Prop :=
  ∀ r ∈ rules, ∀ v ∈ r.2, ¬viable m r.1 v

instance (m : Mask) (rules : List (Char × Word)) : Decidable (exclusion m rules) := by
  unfold exclusion
  infer_instance

theorem pair_ok {k : Key Char} (valid : Cycling k) {p q : Mark}
    (x : p.1 ∈ z13 ++ z32) (y : q.1 ∈ z13 ++ z32) (left : k p.1 = p.2) (right : k q.1 = q.2) :
    allowed p q := by
  unfold allowed
  split
  next he =>
    apply no_double valid p.2
    · simp [left,right,he]
    · intro d hd
      simp at hd
      rcases hd with rfl | rfl <;> assumption
  next ne => exact fun e => ne (left.symm.trans ((congrArg k e).trans right))

theorem mask_ok {k : Key Char} {m : Mask} (valid : Cycling k)
    (right : Matches k m) (seen : ∀ p ∈ m, p.1 ∈ z13 ++ z32) : admissible m := by
  exact fun p hp q hq => pair_ok valid (seen p hp) (seen q hq) (right p hp) (right q hq)

theorem letter_ok {k : Key Char} {m : Mask} (valid : Cycling k)
    (right : Matches k m) (seen : ∀ p ∈ m, p.1 ∈ z13 ++ z32)
    {c : Char} (hc : c ∈ z13 ++ z32) : viable m c (k c) := by
  refine ⟨fun p hp => pair_ok (p := (c,k c)) valid hc (seen p hp) rfl (right p hp), ?_⟩
  rintro rfl hook cross
  exact (twoExclusions k valid (right _ hook).symm).2 (right _ cross).symm

def available (a b : Word) := (placements a b).filter fun m => decide (admissible m)

def screen (a b : Word) (rules : List (Char × Word)) : Prop :=
  (∀ r ∈ rules, r.1 ∈ z13 ++ z32) ∧
  (∀ m ∈ placements a b, ∀ p ∈ m, p.1 ∈ z13 ++ z32) ∧
  (∀ m ∈ available a b, exclusion m rules)

instance (a b : Word) (rules : List (Char × Word)) : Decidable (screen a b rules) := by
  unfold screen
  infer_instance

theorem obey {k : Key Char} {a b : Word} {rules : List (Char × Word)}
    (valid : Cycling k) (len : a.length + b.length = 13) (u : Units k a b)
    (ok : screen a b rules) : Forbidden k rules := by
  obtain ⟨m, member, right⟩ := covers len u
  have seen := ok.2.1 m member
  have chosen : m ∈ available a b :=
    List.mem_filter.mpr ⟨member, decide_eq_true (mask_ok valid right seen)⟩
  intro rule hr letter
  exact ok.2.2 m chosen rule hr _ letter (letter_ok valid right seen (ok.1 _ hr))

end Zodiac.Clues
