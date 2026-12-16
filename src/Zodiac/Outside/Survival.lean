import Zodiac.Outside.Extra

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

def sections (y : Word) :=
  (relaxed (beginning y) ∧ exact (ending y)) ∨ (exact (beginning y) ∧ relaxed (ending y))

def possible (pad extend : Bool) (form : Option Char) (ws : List Word) (x : Word) :=
  ∃ y, fits pad extend form ws x y ∧ sections y

def Survival : Prop :=
  ∀ pad extend form ws x, possible pad extend form ws x ↔
    pad = true ∧ extend = false ∧ form = none ∧ (ws,x) ∈ Attestation.answers

def Narrowing : Prop :=
  ∀ pad extend form ws x y, fits pad extend form ws x y → sections y →
    atPos y 1 = 'K' ∧ atPos y 31 = 'K' ∧ ending y = "OUTWEEK".toList ∧ ¬exact (beginning y)

def leftCase := "OKBOYCOFONEINCHANDARADIANOUTWEEK".toList
def rightCase := "OKBLOCOSONEINCHANDARADIANOUTWEEK".toList

def passes (y x : Word) :=
  let k := fromY y 'R'
  copiesAgree y ∧ y ⊆ Partial.alphabet ∧
  (signs.map k).Nodup ∧ atPos y 8 = atPos y 0 ∧ cycles (small true) y ∧ cycles (large true) y ∧
  (∀ b ∈ (distinctSigns.map k).eraseDups, (distinctSigns.map k).count b ≤ sharedSize true b) ∧
  Terms.position y (target none) (begins none) ∧ x = inferred y 'R' ∧ ending y = "OUTWEEK".toList

instance (y x : Word) : Decidable (passes y x) := by
  unfold passes copiesAgree cycles Terms.position
  infer_instance

theorem confirm : passes leftCase Attestation.first ∧ passes rightCase Attestation.second := by
  decide +kernel

theorem pair (h : passes y x) (u : (ws,x) ∈ Attestation.answers)
    (e : relaxed (beginning y)) : possible true false none ws x := by
  obtain ⟨copy,alpha,nd,eq,cy,cz,budget,pos,r,v⟩ := h
  have sign : signature true false y 'R' := by
    refine ⟨copy,alpha,by decide +kernel,nd,eq,by simp,cy,cz,?_⟩
    intro b
    by_cases m : b ∈ distinctSigns.map (fromY y 'R')
    · exact budget b (List.mem_eraseDups.mpr m)
    rw [List.count_eq_zero_of_not_mem m]
    exact Nat.zero_le _
  have valid := (Inverse.decode ..).mpr ⟨_,sign,r⟩
  refine ⟨y,⟨List.mem_cons_self,Attestation.realize _ _ u,valid,pos⟩,.inl ⟨e,?_⟩⟩
  exact ⟨["OUT".toList,"WEEK".toList],by decide +kernel,v.symm⟩

theorem both : relaxed (beginning leftCase) ∧ relaxed (beginning rightCase) := by
  have m : ["OK".toList,"BOY".toList,"OF".toList] ⊆ lexicon ∧
      ["OK".toList,"BLOCKS".toList] ⊆ lexicon := by decide +kernel
  exact ⟨⟨_,m.1,Forward.preserve (.omit 'C' "OF".toList) "OKBOY".toList⟩,
    ⟨_,m.2,Forward.preserve (.replace 'O' 'K' ['S']) "OKBLOC".toList⟩⟩

theorem survival : Survival := by
  intro pad extend form ws x
  constructor
  · rintro ⟨y,h,s⟩
    obtain ⟨a,e⟩ := s.resolve_right (fun z => opening _ _ _ _ _ _ h z.1)
    obtain ⟨g,r,_⟩ := extra _ _ _ _ _ _ h a e
    exact ⟨g,r,(Attestation.classification _ _ _ h.1 _ _).mp h.2.1⟩
  rintro ⟨rfl,rfl,rfl,u⟩
  have p := Attestation.realize true false u
  obtain ⟨_,t|t⟩ := (Attestation.readings _ _ _ List.mem_cons_self x).mp ⟨ws,p⟩
  · subst x
    exact pair confirm.1 u both.1
  subst x
  exact pair confirm.2 u both.2

theorem narrowing : Narrowing := by
  intro pad extend form ws x y h s
  have g := opening _ _ _ _ _ _ h
  obtain ⟨a,e⟩ := s.resolve_right (fun r => g r.1)
  obtain ⟨_,_,word,b⟩ := extra _ _ _ _ _ _ h a e
  obtain ⟨_,_,_,_,t,_⟩ := shapes _ _ _ _ _ _ h
  exact ⟨b,t.symm.trans b,word,g⟩

end Zodiac.Outside
