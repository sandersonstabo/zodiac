import Zodiac.Orders.Statements
import Zodiac.Interior.Alphabet
import Zodiac.Capacities.Census
import Zodiac.Panel.Total

namespace Zodiac.Orders

open Rotation Counting Panel Multiplicity

theorem recovery_map {s t : Word} (sub : t ⊆ s) (k : Key Char) :
    recovery s t (s.map k) = t.map k := by
  unfold recovery
  apply List.map_congr_left
  intro c hc
  have inside := List.idxOf_lt_length_iff.mpr (sub hc)
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem inside,
    List.getElem_idxOf inside]
  rfl

theorem inverse : Inverse := by
  rintro s t ⟨left,right⟩ P _ ⟨k,hk,rfl⟩
  rw [recovery_map right,recovery_map left]
  exact ⟨⟨k,hk,rfl⟩,rfl⟩

theorem transport {s t : Word} (h : same s t) (P : Key Char → Prop) (n : Nat) :
    Size (Draw s P) n → Size (Draw t P) n := by
  intro count
  apply exchange count
  intro k _ j _
  rw [List.map_inj_left,List.map_inj_left]
  exact ⟨fun x a ha => x a (h.2 ha),fun x a ha => x a (h.1 ha)⟩

theorem fixed : Fixed := by
  intro s t h P n
  exact ⟨transport h P n,transport ⟨h.2,h.1⟩ P n⟩

open Capacities Interior

theorem common : Size (Draw z13 Shared) 128970316800 := by
  have start := Capacities.census.2.1
  have mapped := start.image (List.map letter) (by
    intro a _ b _ eq
    have := congrArg (List.map index) eq
    simpa [List.map_map,Function.comp_def,decode] using this)
  apply mapped.transport
  intro w
  constructor
  · rintro ⟨_,⟨k,good,_,rfl⟩,rfl⟩
    refine ⟨letter ∘ k,⟨fun _ _ => uppercase _,(expanded k).mpr (by simpa using good)⟩,?_⟩
    rw [List.map_map]
  rintro ⟨k,⟨upper,ok⟩,rfl⟩
  let j := index ∘ k
  have agrees (c : Char) (hc : c ∈ z13) : (letter ∘ j) c = k c := encode _ (upper _ hc)
  have extend : Extendable j := by
    obtain ⟨g,hg,cyclic⟩ := ok
    exact (expanded j).mp ⟨g,fun c h => (hg c h).trans (agrees _ h).symm,cyclic⟩
  refine ⟨_,⟨j,by simpa using extend,fun _ _ => rfl,rfl⟩,?_⟩
  rw [List.map_map]
  exact List.map_congr_left agrees

theorem subset {k : Key Char} (h : Eligible k) : Shared k := by
  obtain ⟨_,_,j,eq,_,cycles,letters⟩ := h
  have sameValue := List.map_inj_left.mp eq
  refine ⟨?_,j,sameValue,cycles⟩
  intro c hc
  rw [← sameValue _ hc]
  exact letters _ (List.mem_append_left _ hc)

theorem population : Population := by
  intro signs h
  have all := (fixed _ _ h _ _).mpr common
  have two := (fixed _ _ h _ _).mpr Panel.count
  refine ⟨all,two,(fixed _ _ h _ _).mpr Panel.coreCount,all.diff two ?_⟩
  rintro _ ⟨k,ok,rfl⟩
  exact ⟨k,subset ok,rfl⟩

end Zodiac.Orders
