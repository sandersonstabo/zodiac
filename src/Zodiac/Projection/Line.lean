import Zodiac.Projection.Stock

namespace Zodiac.Projection

open Rotation Runs Counting Window Inverse Terms
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 26000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {both : Bool} {b : Char}

def finalSign (k : Key Char) (extend : Bool) (b : Char) :=
  if extend then k 'K' else b

def line (a : Char) (k : Key Char) (both : Bool) (last : Char) :=
  [a,a,'E','E','T','C','T',k '[',a,k 'M','O','I','N','C','H','E','S'] ++
    afterUnit a both ++ [a,k 'E',k 'N',k 'z',k '0',last,a]

def reading (k : Key Char) (extend both : Bool) (b : Char) :=
  line (k 'A') k both (finalSign k extend b)

def build (k : Key Char) (extend both : Bool) (b : Char) :=
  fromY (reading k extend both b) (k 'K')

def order := "AN0KEzM[CLPW9J|#Okf8?RTGX6FDVj%H".toList

theorem arranged : distinctSigns.Perm order := by decide +kernel

theorem markedStock (k : Key Char) (extend both : Bool) (b : Char) :
    order.map (build k extend both b) =
      signs.map k ++ (signs.map k).take (leadingCount extend) ++ extras extend b ++
        unassigned (k 'A') both := by
  cases extend <;> rfl

theorem allocated (h : rule pad extend both (signs.map k)) (m : b ∈ sparePool)
    (outside : b ∉ signs.map k) :
    alphabetic (build k extend both b) ∧
    ∀ c, (distinctSigns.map (build k extend both b)).count c ≤ sharedSize pad c := by
  have ha : k 'A' ∈ long := h.2.1 (.head _)
  have enough := covers h m outside ha
  dsimp only at enough
  rw [← markedStock] at enough
  constructor
  · intro c hc
    have sub : z13 ++ z32 ⊆ order := by decide +kernel
    exact enough.1 (List.mem_map_of_mem (f := build k extend both b) (sub hc))
  intro c
  rw [(arranged.map _).count_eq c]
  exact enough.2 c

theorem sharedLine (k : Key Char) (extend both : Bool) (b : Char) :
    signs.map (build k extend both b) = signs.map k ∧
    holdsStart extend (build k extend both b) ∧
    z13.map (build k extend both b) = z13.map k ∧
    z32.map (build k extend both b) = reading k extend both b := by
  exact ⟨rfl,⟨rfl,rfl,rfl,by intro e; subst extend; rfl⟩,rfl,rfl⟩

theorem uses (k : Key Char) (extend both : Bool) (b : Char) :
    position (reading k extend both b) distance 11 ∧
    (both = true → ∃ r, position (reading k extend both b) angle r ∧ apart angle distance r 11) := by
  refine ⟨⟨by decide +kernel,rfl⟩,?_⟩
  intro eq
  subst both
  by_cases a : k 'A' = 'S'
  · refine ⟨19,⟨by decide +kernel,?_⟩,by decide +kernel⟩
    unfold reading
    rw [a]
    rfl
  refine ⟨17,⟨by decide +kernel,?_⟩,by decide +kernel⟩
  simp [reading,line,afterUnit,a]
  rfl

end Zodiac.Projection
