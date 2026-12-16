import Zodiac.Swap.Mark

namespace Zodiac.Swap

open Rotation Orders Counting Panel

variable {b : Menu} {P : Key Char → Prop} {pool : Word} {x : Char}

theorem persists {k : Key Char} (x : Char) (h : collision k) : collision (Panel.flip x ∘ k) :=
  ⟨congrArg (Panel.flip x) h.1,congrArg (Panel.flip x) h.2⟩

theorem focus (d : Clean b) (test : ∀ k : Key Char, k '0' = 'B' → (P k ↔ InRow b k))
    (swap : ∀ x ∈ pool, ∀ k, P k → P (Panel.flip x ∘ k)) (hx : x ∈ pool) :
    Size (portion P x) (magnitude (fresh b)) := by
  have sample : Size (portion P 'B') (magnitude (fresh b)) := by
    apply (initial d).transport
    intro w
    constructor
    · rintro ⟨k,⟨e,ok,bind⟩,rfl⟩
      exact ⟨k,⟨e,(test k e).mpr ok,bind⟩,rfl⟩
    rintro ⟨k,⟨e,ok,bind⟩,rfl⟩
    exact ⟨k,⟨e,(test k e).mp ok,bind⟩,rfl⟩
  have result := sample.image (List.map (Panel.flip x)) (by
    intro a _ c _ eq
    rw [← again x a,eq,again])
  apply result.transport
  intro w
  constructor
  · rintro ⟨_,⟨k,⟨eq,h,m⟩,rfl⟩,rfl⟩
    refine ⟨_,⟨?_,swap _ hx _ h,persists _ m⟩,by rw [List.map_map]⟩
    simp [eq,Panel.flip]
  rintro ⟨k,⟨eq,h,m⟩,rfl⟩
  refine ⟨_,⟨_,⟨?_,swap _ hx _ h,persists _ m⟩,rfl⟩,?_⟩
  · simp [eq,Panel.flip]
  simp [List.map_map,Function.comp_def,twice]

theorem projectMark {k j : Key Char} (a : collision k) (b : collision j) :
    minimal.map k = minimal.map j ↔ z13.map k = z13.map j := by
  have word : z13 = ['A','E','N','z','0','K','0','M','0','[','N','A','M'] := by decide +kernel
  simp only [minimal,word,List.map_cons,List.map_nil,List.cons.injEq]
  unfold collision at *
  grind

theorem general (d : Clean b) (test : ∀ k : Key Char, k '0' = 'B' → (P k ↔ InRow b k))
    (nd : pool.Nodup) (bound : ∀ k, P k → k '0' ∈ pool)
    (swap : ∀ x ∈ pool, ∀ k, P k → P (Panel.flip x ∘ k)) :
    Size (Draw z13 (fun k => P k ∧ collision k)) (pool.length * magnitude (fresh b)) := by
  have result := Size.constant nd (portion P) (fun _ h => focus d test swap h) (by
    rintro x _ y _ _ ⟨k,⟨e,_,_⟩,rfl⟩ ⟨j,⟨f,_,_⟩,eq⟩
    exact e.symm.trans ((List.map_inj_left.mp eq '0' (by decide +kernel)).symm.trans f))
  have draw : Size (Draw minimal (fun k => P k ∧ collision k))
      (pool.length * magnitude (fresh b)) := by
    apply result.transport
    intro w
    constructor
    · rintro ⟨_,_,k,⟨_,h⟩,rfl⟩
      exact ⟨k,h,rfl⟩
    rintro ⟨k,h,rfl⟩
    exact ⟨_,bound _ h.1,k,⟨rfl,h⟩,rfl⟩
  exact exchange draw fun _ a _ b => projectMark a.2 b.2

theorem each (d : Clean b) (s : Stable b) :
    Size (Draw z13 (fun k => InRow b k ∧ collision k)) (charge b) :=
  general d (fun _ _ => Iff.rfl) (by decide +kernel : outer.Nodup)
    (fun k h => h.2 '0' (by decide +kernel)) (fun _ hx _ => exchangeable s hx)

end Zodiac.Swap
