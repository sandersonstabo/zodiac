import Zodiac.Forward.Plus

namespace Zodiac.Forward

open Rotation Runs Counting Window Inverse Terms
open Grammar (Expr choices term)

set_option maxRecDepth 8192
set_option maxHeartbeats 94000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend : Bool} {u v w x y z : Word} {i j n : Nat} {a b : Char}
variable {q p : Expr} {d : String}

theorem preserve (h : Near u v) (l : Word) : Near (l ++ u) (l ++ v) := by
  induction l with
  | nil => exact h
  | cons c _ ih => exact .keep c ih

def extension (a : Char) : Word :=
  if a = 'G' then "OLOOLGTWORADIGNSANDANINCHOLEAISL".toList
  else "OGOOL".toList ++ [a] ++ andText a ++ "OAEBILG".toList

theorem realized (pad : Bool) : ∀ a ∈ options pad,
    Grammar.verified pad (extension a) ∧ Terms.position (extension a) (andText a) 6 := by
  cases pad <;> unfold Terms.position <;> decide +kernel

theorem canAnd (h : a ∈ options pad) : admits pad extend (andForm a) := by
  have set : ("TWO",true) ∈ choices "A" ∧ "AND" ∈ joins ∧ ("AN",false) ∈ choices "AN" := by
    decide +kernel
  have f := realized _ _ h
  refine ⟨set.1,set.2.1,set.2.2,?_,_,_,(Inverse.decode ..).mpr ⟨_,Grammar.valid f.1,rfl⟩,f.2⟩
  exact preserve (.replace 'A' a "NSANDANINCH".toList) "TWORADI".toList

def five (pad : Bool) (y : Word) :=
  let l := fromY y 'A'
  copiesAgree y ∧ y ⊆ Partial.alphabet ∧
  (signs.map l).Nodup ∧ atPos y 8 = atPos y 0 ∧
  cycles (small pad) y ∧ cycles (large pad) y ∧
  ∀ b ∈ (distinctSigns.map l).eraseDups, (distinctSigns.map l).count b ≤ sharedSize pad b

instance (pad : Bool) (y : Word) : Decidable (five pad y) := by
  unfold five copiesAgree cycles
  infer_instance

theorem good (h : five pad y) : signature pad false y 'A' := by
  obtain ⟨cy,alpha,nd,eq,c,g,cap⟩ := h
  refine ⟨cy,alpha,by decide +kernel,nd,eq,by simp,c,g,?_⟩
  intro b
  by_cases mem : b ∈ distinctSigns.map (fromY y 'A')
  · exact cap b (List.mem_eraseDups.mpr mem)
  rw [List.count_eq_zero_of_not_mem mem]
  exact Nat.zero_le _

def exampleAt (i : Nat) : Word :=
  if i = 15 then "SCSSOGODSBOLLGHARADIANPLUSONEINC".toList
  else if i = 11 then "SCSOOVODSBLFIVERADIANSPLUSONEINC".toList
  else "SCSOOVOBSTWELVERADIANSPLUSONEINC".toList

theorem existing (pad : Bool) : ∀ t ∈ plusList,
    t.2 ∈ choices "A" ∧ five pad (exampleAt t.1) ∧
      Terms.position (exampleAt t.1) (plusText t.2) t.1 := by
  cases pad <;> unfold Terms.position <;> decide +kernel

theorem canPlus {t : Nat × Expr} (h : t ∈ plusList) : admits pad false (plusForm t) := by
  have r := existing pad _ h
  refine ⟨r.1,by decide +kernel,by decide +kernel,?_,_,_,(Inverse.decode ..).mpr ⟨_,good r.2.1,rfl⟩,r.2.2⟩
  exact preserve (preserve (.omit 'H' []) finalText) (front t.2)

end Zodiac.Forward
