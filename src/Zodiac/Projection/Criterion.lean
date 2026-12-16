import Zodiac.Projection.Line
import Zodiac.Projection.Required

namespace Zodiac.Projection

open Rotation Runs Counting Window Inverse Terms
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 26000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {both : Bool} {b : Char}

def headLine (a : Char) (k : Key Char) :=
  [a,a,'E','E','T','C','T',k '[',a,k 'M','O','I','N','C','H','E','S']

def firstSize (a : Char) := if a = 'L' then 3 else 4

theorem remainder (both : Bool) :
    ∀ a ∈ long, (afterUnit a both).count a = 0 := by cases both <;> decide +kernel

theorem past (ha : a ∈ long) (h : k '[' ≠ a) (m : k 'M' ≠ a) :
    (headLine a k).count a = firstSize a := by
  change a ∈ ['L','O','S'] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl <;> simp [headLine,h,m,firstSize]

theorem regular {d : Char} (p : SizeProfile) (ha : a ∈ long)
    (ac : a ≠ 'C') (h : k '[' ≠ 'C') (m : k 'M' ≠ 'C')
    (br : k '[' ≠ a) (mm : k 'M' ≠ a) (e : k 'E' ≠ a) (n : k 'N' ≠ a)
    (z : k 'z' ≠ a) (o : k '0' ≠ a) (last : d ≠ a)
    (pa : p a = firstSize a) (pc : p 'C' = 1) (both : Bool) :
    cycles p (line a k both d) := by
  intro pair mem
  simp only [Inverse.pairs,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · change 0 + p a = (headLine a k ++ afterUnit a both).count a
    rw [List.count_append,remainder _ _ ha,past ha br mm,pa,Nat.zero_add,Nat.add_zero]
  · change [a].count a + p a =
      ((headLine a k ++ afterUnit a both) ++ [a,k 'E',k 'N',k 'z',k '0',d]).count a
    rw [List.count_append,List.count_append,remainder _ _ ha,past ha br mm,pa]
    simp [e,n,z,o,last,Nat.add_comm]
  change [a,a,'E','E','T'].count 'C' + p 'C' =
    [a,a,'E','E','T','C','T',k '[',a,k 'M','O','I','N'].count 'C'
  simp [ac,h,m,pc]

theorem cyclic (valid : rule pad extend both (signs.map k)) (m : b ∈ sparePool) :
    cycles (small pad) (reading k extend both b) ∧ cycles (large pad) (reading k extend both b) := by
  have ha : k 'A' ∈ long := valid.2.1 (.head _)
  have facts : ∀ a ∈ long, a ≠ 'C' ∧ small pad a = firstSize a ∧ large pad a = firstSize a :=
    by cases pad <;> decide +kernel
  have singles : small pad 'C' = 1 ∧ large pad 'C' = 1 := by cases pad <;> decide +kernel
  obtain ⟨ac,one,two⟩ := facts _ ha
  have nc (s : Char) (mem : s ∈ signs) : k s ≠ 'C' := by
    intro eq
    exact valid.2.2.1 (List.mem_map.mpr ⟨s,mem,eq⟩)
  have ne (s : Char) (mem : s ∈ z13) (away : s ≠ 'A') : k s ≠ k 'A' :=
    fun same => away (simpleOf valid.1.2.1 s mem 'A' (by decide +kernel) same)
  have last : finalSign k extend b ≠ k 'A' := by
    cases extend
    · exact fun (eq : b = k 'A') => ((roomCommon pad).2.2.2.2 _ m).2.1 (eq.symm ▸ ha)
    exact ne 'K' (by decide +kernel) (by decide +kernel)
  have finish (p : SizeProfile) := regular p ha ac
    (nc '[' (by decide +kernel)) (nc 'M' (by decide +kernel))
    (ne '[' (by decide +kernel) (by decide +kernel)) (ne 'M' (by decide +kernel) (by decide +kernel))
    (ne 'E' (by decide +kernel) (by decide +kernel)) (ne 'N' (by decide +kernel) (by decide +kernel))
    (ne 'z' (by decide +kernel) (by decide +kernel)) (ne '0' (by decide +kernel) (by decide +kernel)) last
  exact ⟨finish _ one singles.1 both,finish _ two singles.2 both⟩

theorem criterion : Criterion := by
  intro pad extend both x
  refine ⟨restriction,?_⟩
  rintro ⟨k,h,rfl⟩
  obtain ⟨b,m,outside⟩ := spare h.1.1
  obtain ⟨alpha,limit⟩ := allocated h m outside
  obtain ⟨short,start,emit,read⟩ := sharedLine k extend both b
  obtain ⟨one,two⟩ := cyclic h m
  have clean : simple (build k extend both b) := simpleOf (by rw [short];exact h.1.2.1)
  refine ⟨_,11,⟨_,⟨alpha,clean,makesRun start,emit⟩,read,?_⟩,uses k extend both b⟩
  apply (fitsBoth clean pad).mpr
  rw [read]
  exact ⟨one,two,limit⟩

end Zodiac.Projection
