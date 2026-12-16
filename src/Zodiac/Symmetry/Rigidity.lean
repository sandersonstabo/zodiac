import Zodiac.Symmetry.Graph

namespace Zodiac.Symmetry

open Orders Rotation Counting

variable {s t : Word} {v : View} {f g : Key Char}

theorem Link.alternatives (m : Link s t f g) (h : equivalent v s t) :
    (∀ a ∈ old, f a = a) ∨ ∀ a ∈ old, f a = flip a := by
  have choices (a : Char) (ha : a ∈ old) : a = f a ∨ flip a = f a :=
    (fingerprint a ha _ (m.toOld ha)).mp (m.profiles h ha).symm
  have x : 'z' ∈ old := by decide +kernel
  have y : 'K' ∈ old := by decide +kernel
  have z := choices _ x
  have k := choices _ y
  have ne : f 'z' ≠ f 'K' := fun eq => (by decide : 'z' ≠ 'K') (m.one _ x _ y eq)
  change 'z' = f 'z' ∨ 'K' = f 'z' at z
  change 'K' = f 'K' ∨ 'z' = f 'K' at k
  have other (a : Char) (ha : a ∈ old) (nz : a ≠ 'z') (nk : a ≠ 'K') :
      f a = a ∧ flip a = a := by
    have fix : flip a = a := by unfold flip; split <;> grind
    have := choices a ha
    grind
  have together : (f 'z' = 'z' ∧ f 'K' = 'K') ∨ (f 'z' = 'K' ∧ f 'K' = 'z') := by grind
  rcases together with ⟨a,b⟩|⟨a,b⟩
  · left
    intro c hc
    by_cases p : c = 'z'
    · rwa [p]
    by_cases q : c = 'K'
    · rwa [q]
    exact (other _ hc p q).1
  right
  intro c hc
  by_cases p : c = 'z'
  · rw [p,a]; rfl
  by_cases q : c = 'K'
  · rw [q,b]; rfl
  exact (other _ hc p q).1.trans (other _ hc p q).2.symm

theorem Link.excludes (m : Link s t f g) (h : equivalent v s t) (e : ∀ a ∈ old, f a = flip a) :
    v = .alone := by
  by_cases alone : v = .alone
  · exact alone
  obtain ⟨j,hj,eq⟩ := m.pass h (works tests.2.1 _)
  have triple := (necessary (restrictive hj alone).2).2
  have atFlip (a : Char) (ha : a ∈ old) : j (flip a) = split a := e a ha ▸ eq a ha
  have n : j 'N' = 'G' := atFlip 'N' (by decide +kernel)
  have z : j 'z' = 'G' := atFlip 'K' (by decide +kernel)
  have hook : j '[' = 'G' := atFlip '[' (by decide +kernel)
  exact False.elim ((triple (n.trans hook.symm)).2 (n.trans z.symm))

theorem swapping (s : Word) (hs : same s z13) (w : Word) :
    Draw s (admits .alone) w → Draw (s.map flip) (admits .alone) w := by
  rintro ⟨k,⟨bound,ok⟩,rfl⟩
  have preserves : ∀ a ∈ old, flip a ∈ old ∧ flip (flip a) = a ∧
      ∀ b ∈ old, edge (flip a) (flip b) = edge a b := by decide +kernel
  refine ⟨k ∘ flip,⟨?_,rules.mpr ?_⟩,?_⟩
  · intro c hc
    exact bound _ (inOld.mp (preserves _ (inOld.mpr hc)).1)
  · intro a ha b hb eq
    rw [← (preserves a ha).2.2 b hb]
    exact rules.mp ok _ (preserves _ ha).1 _ (preserves _ hb).1 eq
  rw [List.map_map,List.map_inj_left]
  intro a ha
  exact congrArg k (preserves _ (inOld.mpr (hs.1 ha))).2.1

theorem rigidity : Rigidity := by
  intro s t hs ht v
  constructor
  · intro h
    obtain ⟨f,hf⟩ := rename ht (back h)
    obtain ⟨g,hg⟩ := rename hs h
    have m : Link s t f g := ⟨hs,ht,hf,hg⟩
    rcases m.alternatives h with iden|other
    · left
      have eq : s.map f = s.map id := List.map_congr_left fun _ hc => iden _ (inOld.mpr (hs.1 hc))
      rw [List.map_id,hf] at eq
      exact eq.symm
    right
    refine ⟨m.excludes h other,?_⟩
    rw [← hf,List.map_inj_left]
    exact fun _ hc => (other _ (inOld.mpr (hs.1 hc))).symm
  rintro (rfl|⟨rfl,rfl⟩) w
  · rfl
  refine ⟨swapping s hs w,?_⟩
  have inv : ∀ a ∈ old, flip (flip a) = a := by decide +kernel
  have twice : (s.map flip).map flip = s := by
    rw [List.map_map]
    have h : s.map (flip ∘ flip) = s.map id :=
      List.map_congr_left fun _ hc => inv _ (inOld.mpr (hs.1 hc))
    rwa [List.map_id] at h
  have converted := swapping (s.map flip) ht w
  rwa [twice] at converted

end Zodiac.Symmetry
