import Zodiac.Components.Statements

namespace Zodiac.Components

variable {α β : Type} {k : Nat}

theorem Batch.mono {p q : α → Prop} (h : Batch k p)
    (inc : ∀ x, p x → q x) : Batch k q := by
  obtain ⟨w,inj,hw⟩ := h
  exact ⟨w,inj,fun i => inc (w i) (hw i)⟩

theorem compose : Compose := by
  intro α k cost a b c ab bc
  refine ⟨fun x hx => ab.1 x (bc.1 x hx), ?_⟩
  intro x hx
  rcases ab.2 x hx with hb | ⟨w,inj,hw⟩
  · exact bc.2 x hb
  right
  by_cases all : ∀ i, c (w i)
  · exact ⟨w,inj,fun i => ⟨all i,(hw i).2⟩⟩
  obtain ⟨i,hi⟩ := Classical.not_forall.mp all
  have lower := (bc.2 _ (hw i).1).resolve_left hi
  exact lower.mono fun _ h => ⟨h.1,Nat.le_trans h.2 (hw i).2⟩

theorem combine : Combine := by
  intro α β k f g a a' b b' ha hb
  apply compose (b := fun p : α × β => a' p.1 ∧ b p.2)
  · refine ⟨fun p hp => ⟨ha.1 p.1 hp.1,hp.2⟩, ?_⟩
    intro p hp
    rcases ha.2 _ hp.1 with hx | ⟨w,inj,hw⟩
    · exact Or.inl ⟨hx,hp.2⟩
    right
    exact ⟨fun i => (w i,p.2),fun i j eq => inj i j (congrArg Prod.fst eq),
      fun i => ⟨⟨(hw i).1,hp.2⟩,Nat.add_le_add_right (hw i).2 _⟩⟩
  · refine ⟨fun p hp => ⟨hp.1,hb.1 p.2 hp.2⟩, ?_⟩
    intro p hp
    rcases hb.2 _ hp.2 with hx | ⟨w,inj,hw⟩
    · exact Or.inl ⟨hp.1,hx⟩
    right
    exact ⟨fun i => (p.1,w i),fun i j eq => inj i j (congrArg Prod.snd eq),
      fun i => ⟨⟨hp.1,(hw i).1⟩,Nat.add_le_add_left (hw i).2 _⟩⟩

theorem union : Union := by
  intro α ι k f a a' localH
  constructor
  · rintro x ⟨i,hi⟩
    exact ⟨i,(localH i).1 x hi⟩
  rintro x ⟨i,hi⟩
  rcases (localH i).2 x hi with h | h
  · exact Or.inl ⟨i,h⟩
  right
  exact h.mono fun _ y => ⟨⟨i,y.1⟩,y.2⟩

theorem exactBelow : ExactBelow := by
  intro α k cost a b n cover fewer x hx
  refine ⟨fun ha => ?_, cover.1 x⟩
  rcases cover.2 x ha with hb | many
  · exact hb
  exact False.elim (fewer (many.mono fun _ h => ⟨h.1,Nat.lt_of_le_of_lt h.2 hx⟩))

theorem threshold : Threshold := by
  intro α k cost a b n cover
  refine ⟨fun full => ?_,fun reduced => reduced.mono fun x h => ⟨cover.1 x h.1,h.2⟩⟩
  apply Classical.byContradiction
  intro few
  exact few (full.mono fun x h => ⟨(exactBelow n cover few x h.2).mp h.1,h.2⟩)

theorem combineFlags : CombineFlags := by
  intro α β k f g a a' b b' left right want ha hb
  constructor
  · rintro ⟨x,y⟩ ⟨hx,hy,h⟩
    exact ⟨((ha _).1 x ⟨hx,rfl⟩).1,((hb _).1 y ⟨hy,rfl⟩).1,h⟩
  rintro ⟨x,y⟩ ⟨hx,hy,h⟩
  rcases (combine (ha (left x)) (hb (right y))).2 (x,y)
    ⟨⟨hx,rfl⟩,⟨hy,rfl⟩⟩ with hp | many
  · exact Or.inl ⟨hp.1.1,hp.2.1,h⟩
  right
  apply many.mono
  rintro p ⟨⟨⟨hx',hl⟩,⟨hy',hr⟩⟩,bound⟩
  refine ⟨⟨hx',hy',?_⟩,bound⟩
  rw [hl,hr]
  exact h

end Zodiac.Components
