import Zodiac.Panel.Measure

namespace Zodiac.Panel

open Rotation Covering Counting

def assign (n m a e k z t : Char) : Key Char
  | '0' => 'B'
  | 'N' => n
  | 'M' => m
  | 'A' => a
  | 'E' => e
  | 'K' => k
  | 'z' => z
  | _ => t

theorem held {b : Menu} (h : Clean b) : Size (Hold b 'B') (pieces (fresh b)) := by
  apply (attach 'B' (bodySize (cleaning h))).transport
  intro w
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨n,m,a,e,k,z,t,yes,rfl⟩ := (unpack _ _).mp hv
    let key := assign n m a e k z t
    exact ⟨key,⟨rfl,(lift_iff h (f := key) rfl).mpr yes⟩,rfl⟩
  rintro ⟨f,⟨eq,ok⟩,rfl⟩
  refine ⟨[f 'N',f 'M',f 'A',f 'E',f 'K',f 'z',f '['],(unpack _ _).mpr ?_,?_⟩
  · exact ⟨_,_,_,_,_,_,_,(lift_iff h eq).mp ok,rfl⟩
  simp [order,eq]

def Stable (b : Menu) :=
  ∀ s ∈ inner, ∀ x ∈ outer, x ∈ b.get s ↔ 'B' ∈ b.get s

instance (b : Menu) : Decidable (Stable b) := by unfold Stable; infer_instance

def flip (x a : Char) := if a = x then 'B' else if a = 'B' then x else a

theorem twice (x a : Char) : flip x (flip x a) = a := by unfold flip; grind

theorem again (x : Char) (w : Word) : (w.map (flip x)).map (flip x) = w := by
  simp [List.map_map,Function.comp_def,twice]

theorem exchangeable {x : Char} {b : Menu} {k : Key Char} (s : Stable b) (hx : x ∈ outer)
    (h : InRow b k) : InRow b (flip x ∘ k) := by
  have iff (a c : Char) : flip x a = flip x c ↔ a = c :=
    ⟨fun eq => by rw [← twice x a,eq,twice],fun eq => by rw [eq]⟩
  constructor
  · simpa only [Distinct,Function.comp_apply,ne_eq,iff] using h.1
  intro i hi
  have yes := h.2 _ hi
  have mem := s _ hi x hx
  simp only [Function.comp_apply,flip]
  grind

theorem holding {x : Char} {b : Menu} (d : Clean b) (s : Stable b) (hx : x ∈ outer) :
    Size (Hold b x) (pieces (fresh b)) := by
  have result := (held d).image (List.map (flip x)) (by
    intro a _ c _ eq
    rw [← again x a,eq,again])
  apply result.transport
  intro w
  constructor
  · rintro ⟨_,⟨k,⟨eq,ok⟩,rfl⟩,rfl⟩
    refine ⟨_,⟨?_,exchangeable s hx ok⟩,by rw [List.map_map]⟩
    simp [eq,flip]
  rintro ⟨k,⟨eq,ok⟩,rfl⟩
  refine ⟨_,⟨_,⟨?_,exchangeable s hx ok⟩,rfl⟩,?_⟩
  · simp [eq,flip]
  simp [List.map_map,Function.comp_def,twice]

theorem measured {b : Menu} (d : Clean b) (s : Stable b) : Size (Text b) (volume b) := by
  have nd : outer.Nodup := by decide +kernel
  have result := Size.constant nd (Hold b) (fun _ hx => holding d s hx) (by
    rintro x _ y _ _ ⟨k,⟨a,_⟩,rfl⟩ ⟨j,⟨c,_⟩,eq⟩
    exact a.symm.trans ((List.map_inj_left.mp eq '0' (by decide +kernel)).symm.trans c))
  have draw : Size (Draw order (InRow b)) (volume b) := by
    apply result.transport
    intro w
    constructor
    · rintro ⟨x,_,f,⟨_,ok⟩,rfl⟩
      exact ⟨f,ok,rfl⟩
    rintro ⟨f,ok,rfl⟩
    exact ⟨f '0',ok.2 '0' (by decide +kernel),f,⟨rfl,ok⟩,rfl⟩
  apply exchange draw
  intro f _ g _
  rw [List.map_inj_left,List.map_inj_left]
  have both : order ⊆ z13 ∧ z13 ⊆ order := by decide +kernel
  exact ⟨fun e _ h => e _ (both.2 h),fun e _ h => e _ (both.1 h)⟩

end Zodiac.Panel
