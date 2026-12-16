import Zodiac.Sites.Escape
import Zodiac.Sites.Questions

namespace Zodiac.Sites

open Rotation Clues Covering Partial

def tied (m : Mask) (v : Char) :=
  m.any fun q => "AN0M".toList.contains q.1 && q.2 == v

def switchSite (op : Edit) (site : Nat) (p : Spot) (x : Target) :=
  let m := demands op site p
  let v := value site
  checked op site v p x || tied m v || (op == .replace && site != 11 && aside m v)

def universal (op : Edit) (site : Nat) (f : Spot → Target) :=
  (places op site).all fun p => switchSite op site p (f p)

theorem general {op : Edit} {site : Nat} {f : Spot → Target}
    (pass : universal op site f) (k : Key Char) (h : Required k op site) :
    value site ∈ "AN0M".toList.map k := by
  by_cases hv : value site ∈ "AN0M".toList.map k
  · exact hv
  obtain ⟨⟨p,hp,j,eq,ok,cycles,upper⟩,no,unique⟩ := h
  have sound := original eq cycles upper
  have support := linked eq cycles (bounded op site p) ok
  have test := List.all_eq_true.mp pass p hp
  simp only [switchSite,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at test
  rcases test with (normal|pinned)|⟨⟨rfl,ne⟩,extra⟩
  · simp only [checked,usable support ok,Bool.not_true,Bool.false_or,Bool.or_eq_true,
      Bool.and_eq_true,valid,bne_iff_ne,List.contains_iff_mem,decide_eq_true_eq] at normal
    rcases normal with clearAt|⟨⟨⟨⟨ne,bound⟩,mem⟩,given⟩,move⟩
    · obtain ⟨q,_,hq,works⟩ := placeQuiet sound (outOfRange support clearAt hv)
      exact (no ⟨q,complete.2.2.2.1 hq,works⟩).elim
    exact (ne (unique _ bound ⟨_,mem,realize given sound (transfer support hv move)⟩)).elim
  · simp only [tied,List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at pinned
    obtain ⟨q,mem,inShort,matchLetter⟩ := pinned
    have sub : "AN0M".toList ⊆ inner := by decide +kernel
    exact List.mem_map.mpr ⟨_,inShort,(support.1 q mem (sub inShort)).trans matchLetter⟩
  exact (ne (unique 11 (by decide) (alternative sound (secondary support extra hv))).symm).elim

abbrev Advice := List (Spot × Target)

def choose (table : Advice) (p : Spot) : Target :=
  match table.find? (fun row =>
    (row.1.1 == 0 || row.1.1 == p.1) && (row.1.2 == 0 || row.1.2 == p.2)) with
  | some row => row.2
  | none => (0,0,0)

end Zodiac.Sites
