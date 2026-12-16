import Zodiac.Competition.Letters
import Zodiac.Competition.Distance

namespace Zodiac.Competition

open Rotation Partial Counting

def shuffled : Slots → Slots
  | (a,b,c,d,e,f,g) => (a,b,c,f,d,g,e)

def inverse : Slots → Slots
  | (a,b,c,d,e,f,g) => (a,b,c,e,g,d,f)

def choices (s : Bool) :=
  (letter 'A').prod (any.prod ((letter 'M').prod ((letter 'N').prod (any.prod (circle s)))))

def results (s : Bool) := one.times (all.times (one.times (one.times (all.times (oCount s)))))

theorem counts (s : Bool) : (choices s).summary (results s) :=
  together (single (by decide +kernel : 'A' ∈ alphabet)) (together arbitrary
    (together (single (by decide +kernel : 'M' ∈ alphabet))
      (together (single (by decide +kernel : 'N' ∈ alphabet)) (together arbitrary (square s)))))

theorem words (v w : Slots) (eq : phrase v = phrase w) : v = w := by
  obtain ⟨a,b,c,d,e,f,g⟩ := v
  obtain ⟨h,i,j,k,l,m,n⟩ := w
  simpa [phrase] using eq

theorem forSlots (s : Bool) (v : Slots) (b : Nat) :
    (choices s).reach b v ↔ phrase (shuffled v) ⊆ alphabet ∧ closest s (shuffled v) ≤ b := by
  obtain ⟨a,b,c,d,e,f,g⟩ := v
  rw [shuffled,capitals]
  simp only [choices,Graded.reach,Graded.prod,Graded.join,letter,any,circle,closest,
    Nat.zero_add,Nat.add_assoc]
  grind

theorem report {s : Bool} {i n : Nat} (h : Size ((choices s).reach i) n) : Size (fits s i) n := by
  have image := h.image (fun v => phrase (shuffled v)) (by
    intro v _ w _ eq
    exact congrArg inverse (words _ _ eq))
  apply image.transport
  intro text
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨valid,le⟩ := (forSlots s v i).mp hv
    exact ⟨valid,_,rfl,(distance s _ valid _).mpr le⟩
  rintro ⟨valid,v,rfl,hv⟩
  exact ⟨inverse v,(forSlots _ _ _).mpr ⟨valid,(distance _ _ valid _).mp hv⟩,rfl⟩

theorem census : Census := by
  obtain ⟨a,b,c⟩ := reach (counts true)
  obtain ⟨d,e,f⟩ := reach (counts false)
  exact ⟨report d,report a,report e,report b,report f,report c⟩

theorem unrestricted : Unrestricted := by
  have count := together arbitrary (together arbitrary (together arbitrary
    (together arbitrary (together arbitrary (together arbitrary arbitrary)))))
  apply (count.1.image phrase (fun a _ b _ h => words a b h)).transport
  intro text
  constructor
  · rintro ⟨⟨a,b,c,d,e,f,g⟩,h,rfl⟩
    exact ⟨(capitals ..).mpr h.1,_,rfl⟩
  rintro ⟨valid,⟨a,b,c,d,e,f,g⟩,rfl⟩
  exact ⟨_,⟨(capitals ..).mp valid,rfl⟩,rfl⟩

end Zodiac.Competition
