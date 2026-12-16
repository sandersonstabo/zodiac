import Zodiac.Marginal.Selections

namespace Zodiac.Marginal

open Rotation Counting Distance

def bundle (s w : Word) := ∃ v, injective v ∧ stencil v = s ∧ v.plain = w

def rebuild (h a m e z : Char) : Word → Word
  | [n,o,k] => [a,e,n,z,o,k,o,m,o,h,n,a,m]
  | _ => []

def hiddenLetters (w : Word) := [2,4,5].map fun i => w[i]?.getD ' '

theorem bundleCount (s : Word) (hs : selection Partial.alphabet 5 s) :
    Size (bundle s) 7980 := by
  have az : Partial.alphabet.Nodup := by decide +kernel
  have len : (available s).length = 21 := by
    rw [available,Board.removeSize az hs.2.1 hs.1,hs.2.2]
    rfl
  have count := selectionCount ['N','0','K'] (available s) (by decide +kernel) (az.filter _)
  rw [len] at count
  have split : ∃ h a m e z, s = [h,a,m,e,z] := by
    have ok := hs.2.2
    match s with
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at ok
    | [h,a,m,e,z] => exact ⟨h,a,m,e,z,rfl⟩
  obtain ⟨h,a,m,e,z,rfl⟩ := split
  have three (u : Word) (hu : selection (available [h,a,m,e,z]) 3 u) :
      ∃ n o k, u = [n,o,k] := by
    have ok := hu.2.2
    match u with
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at ok
    | [n,o,k] => exact ⟨n,o,k,rfl⟩
  have recover (u : Word) (hu : selection (available [h,a,m,e,z]) 3 u) :
      hiddenLetters (rebuild h a m e z u) = u := by
    obtain ⟨n,o,k,rfl⟩ := three u hu
    rfl
  have candidate := count.image (rebuild h a m e z) (by
    intro u hu v hv eq
    rw [←recover u hu,eq,recover v hv])
  apply candidate.transport
  intro w
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨n,o,k,rfl⟩ := three u hu
    exact ⟨⟨⟨z,o,k⟩,⟨n,a,m⟩,e,h⟩,(decomposition _).mpr ⟨hs,hu⟩,rfl,rfl⟩
  · rintro ⟨v,ok,sg,rfl⟩
    have hm := ((decomposition _).mp ok).2
    rw [sg] at hm
    refine ⟨missing v,hm,?_⟩
    simp only [stencil,List.cons.injEq] at sg
    simp only [missing,rebuild,PairChoice.plain]
    grind

theorem allGroups : AllGroups := by
  have base : Size (selection Partial.alphabet 5) 7893600 :=
    selectionCount "[AMEz".toList Partial.alphabet (by decide +kernel) (by decide +kernel)
  refine ⟨base,bundleCount,?_⟩
  have unique : ∀ a, selection Partial.alphabet 5 a → ∀ b, selection Partial.alphabet 5 b →
      ∀ w, bundle a w → bundle b w → a = b := by
    rintro a _ b _ w ⟨u,_,rfl,rfl⟩ ⟨v,_,rfl,e⟩
    rw [blockParameterization.2.2 _ _ e]
  apply (Profiles.fiber base bundle bundleCount unique).transport
  intro w
  constructor
  · rintro ⟨_,_,v,h,_,rfl⟩
    exact ⟨v,h,rfl⟩
  · rintro ⟨v,h,rfl⟩
    exact ⟨stencil v,((decomposition v).mp h).1,v,h,rfl,rfl⟩

end Zodiac.Marginal
