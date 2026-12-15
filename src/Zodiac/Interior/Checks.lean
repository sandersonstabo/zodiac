import Zodiac.Interior.Complete
import Zodiac.Interior.Optimal

namespace Zodiac.Interior

open Rotation Clues Partial

def insertions (c : Char) : Word → List Word
  | [] => [[c]]
  | a::s => (c::a::s) :: (insertions c s).map (List.cons a)

def permute : Word → List Word
  | [] => [[]]
  | c::s => (permute s).flatMap (insertions c)

def ok (m : Mask) :=
  (signs m).Nodup ∧ z13 ⊆ signs m ∧ m.length ≤ 23 ∧
    ∀ a ∈ values m, ∃ w ∈ permute (fiber m a),
      w.Nodup ∧ List.IsInfix (retain (fiber m a) z13) (copies w 3) ∧
        List.IsInfix (retain (fiber m a) z32) (copies w 3)

instance (m : Mask) : Decidable (ok m) := by
  unfold ok
  infer_instance

theorem realize {m : Mask} (pass : ok m) : Realized m := by
  apply (criterion _ pass.1 pass.2.1 pass.2.2.1).mpr
  intro a
  by_cases present : a ∈ values m
  · obtain ⟨w,_,nd,x,y⟩ := pass.2.2.2 a present
    exact ⟨w,nd,⟨3,x⟩,⟨3,y⟩⟩
  have empty : fiber m a = [] := by
    cases eq : fiber m a with
    | nil => rfl
    | cons i t =>
      exact False.elim (present (value_iff.mpr ⟨i,fiber_iff.mp (by rw [eq]; simp)⟩))
  rw [empty]
  exact ⟨[],by simp,⟨0,by decide +kernel⟩,⟨0,by decide +kernel⟩⟩

def feasible (k : Key Char) (ms : List Mask) :=
  ∀ m ∈ ms, m ∈ options ∧ ok (base k ++ m).eraseDups

instance (k : Key Char) (ms : List Mask) : Decidable (feasible k ms) := by
  unfold feasible
  infer_instance

theorem exactChoices {k : Key Char} {ms : List Mask} (must : Restrict k ms)
    (can : feasible k ms) : ExactChoices k ms := by
  intro m
  constructor
  · intro hm
    obtain ⟨valid,h⟩ := can _ hm
    obtain ⟨other,cycles,fill,_⟩ := realize h
    refine ⟨valid,other,cycles,?_,fun q hq => fill q (by simp [hq])⟩
    intro j hj
    apply fill (j,k j)
    simp [base,Rotation.old]
    exact .inl ⟨j,hj,rfl,rfl⟩
  exact fun h => must.2.2 m h.1 h.2

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem complete : Complete := by
  obtain ⟨a,b,e,f⟩ := restrictions
  exact ⟨exactChoices a (by decide +kernel),exactChoices b (by decide +kernel),
    exactChoices e (by decide +kernel),exactChoices f (by decide +kernel)⟩

end Zodiac.Interior
