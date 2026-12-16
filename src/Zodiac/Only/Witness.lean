import Zodiac.Only.Force

namespace Zodiac.Only

open Rotation Clues Partial Covering Turns

instance (w : Schedule) (p : Spot) : Decidable (possible w p) := by
  unfold possible CoversAll Multiplicity.Upper Matches
  infer_instance

def layout (r : Nat) : Schedule :=
  assign (match r with
    | 15 => "IAMNOTNYBFZZZSZCHERADIANSZZZZZZZ"
    | 16 => "IAMNOTNYBFZZZSZCHEZRADIANSZZZZZZ"
    | 17 => "IAMNOTNYBFZZZSZCHEZZRADIANSZZZZZ"
    | 18 => "IAMNOTNYBFZZZSZCHEZZZRADIANSZZZZ"
    | 19 => "IAMNOTNYBFZZZSZCHEZZZZRADIANSZZZ"
    | _  => "IAMNOTNYSBZZZSZCHEZZZZZRADIANZZZ")

def retain := {(assign "AAMNOTNYBFZZZDZZRAIANSINCHESZZZZ") with
  deck := "ANz0KM[C9J|#Okf8?RTGX6FDVj%HLPWE".toList}

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

theorem sample : ∀ r ∈ [15,16,17,18,19,20], possible (layout r) (r,9) ∧ both skips (layout r) = 4 ∧
    both breaks (layout r) = 3 := by decide +kernel

theorem places : Places := by
  refine ⟨?_,fun r h => ⟨layout r,sample r h⟩⟩
  intro p
  constructor
  · rintro ⟨w,h,le⟩
    obtain ⟨_,i,a,b,_⟩ := forced _ _ h le
    exact ⟨i,a,b⟩
  rcases p with ⟨r,i⟩
  rintro ⟨rfl,lo,hi⟩
  have s := sample r (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)
  exact ⟨layout r,s.1,Nat.le_of_eq s.2.1⟩

theorem retained : Retain := by
  constructor
  · intro p w h fixed
    have distance := nearest w.key
    have two := h.2.2.2
    rcases distance.2.mp (by omega) with a | i
    · exact keepingA h a
    have bad : w.key 'A' = 'I' := (keys i).1
    have good : w.key 'A' = 'A' := fixed ('A','A') (by decide +kernel)
    simp [good] at bad
  refine ⟨(12,19),retain,?_⟩
  unfold Matches
  decide +kernel

end Zodiac.Only
