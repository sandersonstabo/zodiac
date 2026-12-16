import Zodiac.Projection.Criterion
import Zodiac.Projection.Nested

namespace Zodiac.Projection

open Rotation Runs Counting Window Inverse Terms
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 26000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {both : Bool} {b : Char}

def stages (pad extend both : Bool) :=
  let all := areaLeft pad
  let high := doubleLeft both
  [long,high,high,if extend then high else all,all,all,all,all]

theorem legitimate (pad extend both : Bool) : grows [] (stages pad extend both) := by
  cases pad <;> cases extend <;> cases both <;> simp only [stages,grows] <;> decide +kernel

theorem wide (pad both : Bool) : long ⊆ doubleLeft both ∧ doubleLeft both ⊆ areaLeft pad := by
  cases pad <;> cases both <;> decide +kernel

def partition (pad extend both : Bool) (v : Word) :=
  v.take 1 ⊆ long ∧ v.take (leadingCount extend) ⊆ doubleLeft both ∧ v ⊆ areaLeft pad

theorem blocks (len : v.length = 8) :
    respects (stages pad extend both) v ↔ partition pad extend both v := by
  obtain ⟨k,rfl⟩ := label len
  obtain ⟨narrow,spread⟩ := wide pad both
  change respects (stages pad extend both)
    [k 'A',k 'N',k '0',k 'K',k 'E',k 'z',k 'M',k '['] ↔ partition pad extend both
    [k 'A',k 'N',k '0',k 'K',k 'E',k 'z',k 'M',k '[']
  cases extend <;>
    simp only [respects,stages,partition,leadingCount,Bool.false_eq_true,ite_false,ite_true,List.take_succ_cons,
      List.take_zero,List.cons_subset,List.nil_subset,and_true]
  · exact ⟨fun ⟨a,n,c,t⟩ => ⟨a,⟨narrow a,n,c⟩,spread (narrow a),spread n,spread c,t⟩,
      fun ⟨a,⟨_,n,c⟩,_,_,_,t⟩ => ⟨a,n,c,t⟩⟩
  exact ⟨fun ⟨a,n,c,d,t⟩ => ⟨a,⟨narrow a,n,c,d⟩,spread (narrow a),spread n,spread c,spread d,t⟩,
      fun ⟨a,⟨_,n,c,d⟩,_,_,_,_,t⟩ => ⟨a,n,c,d,t⟩⟩

theorem staged (pad extend both : Bool) (v : Word) :
    selections [] (stages pad extend both) v ↔ rule pad extend both v := by
  constructor
  · rintro ⟨nd,h⟩
    have len : v.length = 8 := selectedLength h
    obtain ⟨first,second,all⟩ := (blocks len).mp h
    have clean (c : Char) (m : c ∈ v) : c ≠ 'C' ∧ c ≠ 'H' := by
      simpa using (List.mem_filter.mp (all m)).2
    refine ⟨⟨len,nd,List.Subset.trans all (fun {_} m => (List.mem_filter.mp m).1),
      List.Subset.trans second (fun {_} m => (List.mem_filter.mp m).1)⟩,first,
      fun m => (clean _ m).1 rfl,fun m => (clean _ m).2 rfl,?_⟩
    rintro rfl mem
    exact (by decide +kernel : 'D' ∉ doubleLeft true) (second mem)
  intro h
  obtain ⟨all,second⟩ := screened h
  exact ⟨h.1.2.1,(blocks h.1.1).mpr ⟨h.2.1,second,all⟩⟩

theorem total (pad extend both : Bool) :
    Size (admits pad extend both) (draws 0 (stages pad extend both)) := by
  have words := (cardinal (legitimate pad extend both) (by simp)).transport (staged pad extend both)
  apply (words.image literal (fun _ h _ g => uniqueLabel h.1.1 g.1.1)).transport
  intro x
  rw [criterion]
  constructor
  · rintro ⟨v,h,rfl⟩
    obtain ⟨k,rfl⟩ := label h.1.1
    exact ⟨k,h,rfl⟩
  rintro ⟨k,h,rfl⟩
  exact ⟨_,h,rfl⟩

end Zodiac.Projection
