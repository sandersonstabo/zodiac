import Zodiac.Window.Options
import Zodiac.Marginal.Assigned

namespace Zodiac.Window

open Rotation Runs Counting

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {x v : Word}

variable {s : Tones} {a o n : Char}

def literal (v : Word) := [0,4,1,5,2,3,2,6,2,7,1,0,6].map (fun i => v.getD i ' ')

theorem encode (k : Key Char) : literal (signs.map k) = z13.map k := rfl

theorem label (len : v.length = 8) : ∃ k : Key Char, signs.map k = v :=
  Marginal.Coincidence.render signs v (by decide +kernel) (by rw [len]; rfl)

theorem uniqueLabel {w : Word} (a : v.length = 8) (b : w.length = 8)
    (eq : literal v = literal w) : v = w := by
  obtain ⟨k,rfl⟩ := label a
  obtain ⟨l,rfl⟩ := label b
  exact agrees eq

theorem marked (w : witness k extend x) : k 'C' = k 'A' :=
  (w.2.2.1.2.2 0 (by cases extend <;> decide)).symm

theorem sameNine (w : witness k extend x) :
    k '9' = k 'C' ↔ k '9' ∈ (signs.map k).take 1 := by
  rw [marked w]
  exact List.mem_singleton.symm

theorem drawnIff (len : v.length = 8) :
    draws pad extend (literal v,o,n) ↔ basic pad extend v ∧ permitted pad v o n := by
  obtain ⟨k,rfl⟩ := label len
  exact pairs pad extend k o n

theorem mustEqual (hv : toneWord pad s v) (hx : basic pad extend v) (first : v.take 1 ⊆ long)
    (more : 0 < options pad true s) :
    forced pad extend (literal v) ↔ options pad false s = 1 := by
  obtain ⟨k,rfl⟩ := label hx.1
  obtain ⟨o,ho⟩ := (nonzero (optionsCorrect _ hv)).mp more
  rw [uniquePick hv ho,encode]
  constructor
  · intro h n hn
    apply Classical.byContradiction
    intro eq
    have alt := (pairs pad extend k o n).mpr ⟨hx,first,ho,.inr hn,Ne.symm eq⟩
    obtain ⟨u,w,p,q,_,rfl⟩ := alt
    have mem := (sameNine w).mp (h.2 u w p q)
    rw [agrees w.2.2.2] at mem
    exact apartPick hn mem
  intro h
  refine ⟨realizes ⟨hx,first,pickIff.mp ⟨o,ho⟩⟩,?_⟩
  intro u w p q
  have r := (pairs pad extend k (u 'O') (u '9')).mp ⟨u,w,p,q,rfl,rfl⟩
  rw [sameNine w,agrees w.2.2.2]
  rcases r.2.2.2.1 with yes|no
  · exact yes
  exact False.elim (r.2.2.2.2 ((h _ (monotonePick r.2.2.1)).trans (h _ no).symm))

theorem strictIff (hv : toneWord pad s v) :
    strict pad extend v ↔ basic pad extend v ∧ v.take 1 ⊆ long ∧ 0 < options pad true s := by
  unfold strict
  rw [nonzero (optionsCorrect _ hv),pickIff]

theorem fixedIff (hv : toneWord pad s v) (len : v.length = 8) :
    fixed pad extend (literal v) ↔ basic pad extend v ∧ v.take 1 ⊆ long ∧ 0 < options pad true s := by
  obtain ⟨k,rfl⟩ := label len
  rw [← strictIff hv,encode,extension]
  constructor
  · rintro ⟨l,h,eq⟩
    rwa [agrees eq] at h
  exact fun h => ⟨k,h,rfl⟩

theorem forcedIff (hv : toneWord pad s v) (len : v.length = 8) :
    forced pad extend (literal v) ↔ basic pad extend v ∧ v.take 1 ⊆ long ∧
      0 < options pad true s ∧ options pad false s = 1 := by
  constructor
  · intro f
    obtain ⟨b,l,h⟩ := (fixedIff hv len).mp f.1
    exact ⟨b,l,h,(mustEqual hv b l h).mp f⟩
  rintro ⟨b,l,h,one⟩
  exact (mustEqual hv b l h).mpr one

end Zodiac.Window
