import Zodiac.Marginal.Trigrams

namespace Zodiac.Marginal

theorem blockParameterization : BlockParameterization := by
  refine ⟨fun v => ⟨rfl,rfl⟩,fun key => rfl,?_⟩
  rintro ⟨⟨a,b,c⟩,⟨d,e,f⟩,g,h⟩ ⟨⟨j,k,l⟩,⟨m,n,o⟩,p,q⟩ eq
  simp only [PairChoice.plain,List.cons.injEq] at eq
  grind

def firstBlock (p : Language) (k : Nat) (cue : List Char) (v : PairChoice) :=
  ((List.range 4).map (factor p k cue v.plain)).prod

def laterBlock (p : Language) (k : Nat) (v : PairChoice) :=
  (((List.range 9).map (fun i => 4+i)).map (factor p k [] v.plain)).prod

theorem cueSplit (p : Language) (k : Nat) (hk : k ≤ 4) (cue : List Char)
    (signs : PairChoice → Nat) (v : PairChoice) :
    messageMass p k cue signs v = signs v * (firstBlock p k cue v * laterBlock p k v) := by
  unfold messageMass firstBlock laterBlock
  rw [show 13 = 4 + 9 from rfl,List.range_add,List.map_append,List.prod_append]
  congr 3
  apply List.map_congr_left
  intro j hj
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
  have hs : k ≤ (v.plain.take (4+i)).reverse.length := by
    simp only [List.length_reverse,List.length_take,PairChoice.plain,List.length_cons,List.length_nil]
    omega
  simp only [factor,List.reverse_append,List.take_append_of_le_length hs]

theorem cueEffect : CueEffect := by
  intro p k hk signs v h a b
  simp only [cueSplit p k hk]
  have same (cue : List Char) :
      firstBlock p k cue {v with hook := h} = firstBlock p k cue v := rfl
  rw [same a,same b]
  ac_rfl

end Zodiac.Marginal
