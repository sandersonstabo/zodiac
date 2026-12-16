import Zodiac.Window.Joined

namespace Zodiac.Window

open Rotation Runs Counting

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {x v : Word}

def pick (pad : Bool) (v : Word) (round : Bool) (a : Char) :=
  (a ∈ lone pad ∧ a ∉ v) ∨ (a ∈ long ∧ a ∉ v.take (firstSet round))

def permitted (pad : Bool) (v : Word) (o n : Char) :=
  v.take 1 ⊆ long ∧ pick pad v true o ∧
    (n ∈ v.take 1 ∨ pick pad v false n) ∧ o ≠ n

def named (pad extend : Bool) (k : Key Char) (o n : Char) :=
  inBoth k extend o n (small pad) (large pad)

def Pairs : Prop :=
  ∀ pad extend k o n, named pad extend k o n ↔
    basic pad extend (signs.map k) ∧ permitted pad (signs.map k) o n

def draws (pad extend : Bool) (t : Word × Char × Char) :=
  ∃ k, witness k extend t.1 ∧ fits k (small pad) ∧ fits k (large pad) ∧
    k 'O' = t.2.1 ∧ k '9' = t.2.2

def forced (pad extend : Bool) (x : Word) :=
  fixed pad extend x ∧ ∀ k, witness k extend x → fits k (small pad) → fits k (large pad) →
    k '9' = k 'C'

def PairTotals : Prop :=
  Size (draws false false) 4252469760 ∧ Size (draws false true) 1684126080 ∧
  Size (draws true false) 63518374080 ∧ Size (draws true true) 20100407040 ∧
  Size (forced false false) 508032 ∧ Size (forced false true) 175392 ∧
  Size (forced true false) 0 ∧ Size (forced true true) 0

variable {o n a : Char} {round : Bool}

theorem pin (w : witness k extend x) (one : fits k (small pad)) (two : fits k (large pad))
    (no : k (mark round) ∉ (signs.map k).take (firstSet round)) :
    pick pad (signs.map k) round (k (mark round)) := by
  have seen : mark round ∈ z13 ++ z32 := by cases round <;> decide +kernel
  have tab := allowed pad _ (w.1 _ seen)
  have eq := locked one two (mark round) (by cases round <;> decide +kernel)
  have pos := available one _ seen
  by_cases single : small pad (k (mark round)) = 1
  · refine .inl ⟨tab.2.2.1.mpr ⟨single,by omega⟩,?_⟩
    intro used
    obtain ⟨b,hb,e⟩ := List.mem_map.mp used
    have never : ∀ c ∈ signs, mark round ≠ c := by cases round <;> decide +kernel
    have bad := double one seen (List.mem_append_left _ ((signsSeen _).mp hb)) (never _ hb) e.symm
    omega
  exact .inr ⟨tab.2.2.2.mpr ⟨by omega,eq⟩,no⟩

theorem freeNine (w : witness k extend x) (one : fits k (small pad)) (two : fits k (large pad)) :
    k '9' ∈ (signs.map k).take 1 ∨ pick pad (signs.map k) false (k '9') := by
  by_cases eq : k '9' = k 'A'
  · exact .inl (List.mem_singleton.mpr eq)
  have table : ∀ c ∈ "N0K".toList, c ∈ z13 ++ z32 ∧ blocked '9' c := by decide +kernel
  have apart (c : Char) (hc : c ∈ "N0K".toList) : k '9' ≠ k c :=
    longSeparation (asReduced w.2.1 one) (table c hc).1 (table c hc).2
  right
  apply pin (round := false) w one two
  change k '9' ∉ [k 'A',k 'N',k '0',k 'K']
  simp [eq,apart 'N' (by decide +kernel),apart '0' (by decide +kernel),apart 'K' (by decide +kernel)]

theorem pins (w : witness k extend x) (one : fits k (small pad)) (two : fits k (large pad)) :
    permitted pad (signs.map k) (k 'O') (k '9') := by
  have separate : k 'O' ≠ k '9' := longSeparation (asReduced w.2.1 one)
    (by decide +kernel) (by decide +kernel)
  exact ⟨(necessity w one two).2.1,pin (round := true) w one two (freeO w one),
    freeNine w one two,separate⟩

theorem restrictPairs (h : named pad extend k o n) :
    basic pad extend (signs.map k) ∧ permitted pad (signs.map k) o n := by
  obtain ⟨l,w,one,two,rfl,rfl⟩ := h
  rw [← agrees w.2.2.2]
  exact ⟨needed w w one two,pins w one two⟩

end Zodiac.Window
