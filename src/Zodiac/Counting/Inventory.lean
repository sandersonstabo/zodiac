import Zodiac.Counting.Standard
import Zodiac.Counting.Trials

namespace Zodiac.Counting

open Misprint Completion Rotation

variable {p : Placement} {e : Extra} {w : Word} {g k : Key Char} {f : Copy}

theorem readEqual :
    Agrees p g f k ↔ long.map (fun i => k (f i)) = (printed p).map g := by
  unfold printed Agrees
  rw [List.map_map,List.map_inj_left]
  rfl

theorem capsIff : Capitals p g ↔ ∀ s ∈ printed p, g s ∈ upper := by
  unfold printed
  rw [List.forall_mem_map]
  rfl

theorem emptyRules : Standard p [] upper g ↔ Test p g ∧ Capitals p g := by
  simp [Standard,Supply,capsIff]

theorem comesFrom (ok : possible p) : Local p [] w ↔ Reading p w := by
  constructor
  · rintro ⟨g,⟨t,st⟩,rfl⟩
    obtain ⟨u,cap⟩ := emptyRules.mp t
    obtain ⟨f,k,h,same,inside⟩ := (restricted _ ok g).mpr ⟨u,st,cap⟩
    exact ⟨f,k,h,inside,readEqual.mp same⟩
  · rintro ⟨f,k,h,inside,rfl⟩
    have same := canonical p (permitted ok) f k h
    obtain ⟨t,st,cap⟩ := (restricted _ ok k).mp ⟨f,k,h,same,inside⟩
    exact ⟨k,⟨emptyRules.mpr ⟨t,cap⟩,st⟩,(readEqual.mp same).symm⟩

theorem unrestricted (ok : possible p) : Basis p [] upper w ↔ Full p w := by
  constructor
  · rintro ⟨g,t,rfl⟩
    obtain ⟨u,cap⟩ := emptyRules.mp t
    obtain ⟨f,k,h,same⟩ := (characterization _ ok g).mpr u
    exact ⟨f,k,h,readEqual.mp same,List.forall_mem_map.mpr (capsIff.mp cap)⟩
  · rintro ⟨f,k,h,rfl,cap⟩
    have same := canonical p (permitted ok) f k h
    rw [readEqual.mp same] at cap
    have t := (characterization _ ok k).mp ⟨f,k,h,same⟩
    exact ⟨k,emptyRules.mpr ⟨t,capsIff.mpr (List.forall_mem_map.mp cap)⟩,(readEqual.mp same).symm⟩

theorem usedIff (c : Char) : Stream p g c ≠ [] ↔ c ∈ (printed p).map g := by
  constructor
  · intro ne
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨present,eq⟩ := List.mem_filter.mp hx
    exact List.mem_map.mpr ⟨x,present,of_decide_eq_true eq⟩
  · intro h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    have yes : x ∈ Stream p g (g x) := List.mem_filter.mpr ⟨hx,by simp⟩
    exact fun eq => by simp [eq] at yes

def Absent (w : Word) := 'F' ∉ w ∧ 'M' ∉ w

theorem missingIff : Basis p e reduced w ↔ Basis p e upper w ∧ Absent w := by
  have no : ∀ c ∈ reduced, c ≠ 'F' ∧ c ≠ 'M' := by decide
  have yes : ∀ c ∈ upper, c ≠ 'F' → c ≠ 'M' → c ∈ reduced := by decide
  constructor
  · rintro ⟨g,⟨t,s,m⟩,rfl⟩
    refine ⟨⟨g,⟨t,s,fun x hx => subUpper (m x hx)⟩,rfl⟩,?_,?_⟩
    · intro mem
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp mem
      exact (no _ (m _ hx)).1 eq
    · intro mem
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp mem
      exact (no _ (m _ hx)).2 eq
  · rintro ⟨⟨g,⟨t,s,m⟩,rfl⟩,hf,hm⟩
    refine ⟨g,⟨t,s,?_⟩,rfl⟩
    intro x hx
    exact yes _ (m _ hx) (fun eq => hf (List.mem_map.mpr ⟨x,hx,eq⟩))
      (fun eq => hm (List.mem_map.mpr ⟨x,hx,eq⟩))

theorem localIff : Local p e w ↔ Basis p e upper w ∧ (Reserve p ∨ ¬Absent w) := by
  constructor
  · rintro ⟨g,⟨t,s⟩,rfl⟩
    refine ⟨⟨g,t,rfl⟩,?_⟩
    rw [Stock,usedIff,usedIff] at s
    exact s.imp_right fun mem h => mem.elim h.1 h.2
  · rintro ⟨⟨g,t,rfl⟩,s⟩
    refine ⟨g,⟨t,?_⟩,rfl⟩
    rw [Stock,usedIff,usedIff]
    unfold Absent at s
    grind

theorem basisCount (h : (p,e) ∈ trials) : Size (Basis p e upper) (Count p e upper) :=
  basisSize (trialTable _ h).1 (allowed h (.inl rfl))

theorem limitedCount (h : (p,e) ∈ trials) : Size (Local p e) (Limited p e) := by
  unfold Limited
  split
  next r => exact (basisCount h).transport (fun w => by simp [localIff,r])
  next r =>
    have without : Size (Basis p e reduced) (Count p e reduced) :=
      basisSize (trialTable _ h).1 (allowed h (.inr rfl))
    apply ((basisCount h).diff without (fun _ a => (missingIff.mp a).1)).transport
    intro w
    rw [localIff,missingIff]
    grind

end Zodiac.Counting
