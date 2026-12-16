import Zodiac.Forward.Left

namespace Zodiac.Forward

open Rotation Runs Counting Window Inverse Terms
open Grammar (Expr choices term)

set_option maxRecDepth 8192
set_option maxHeartbeats 94000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend : Bool} {u v w x y z : Word} {i j n : Nat} {a b : Char}
variable {q p : Expr} {d : String}

def earlier21 : List Expr :=
  [("A",false),("ZERO",true),("TWO",true),("SIX",true),
   ("HALF",false),("AHALF",false),("ONEHALF",false)]

def earlier22 : List Expr :=
  [("ONE",false),("A",false),("FIVE",true),("TWELVE",true),("HALFA",false)]

def plausible (j : Nat) (q : Expr) :=
  j ∈ [21,22,23,24] ∧ (j = 21 → q ∈ earlier21) ∧ (j = 22 → q ∈ earlier22)

instance (j : Nat) (q : Expr) : Decidable (plausible j q) := by
  unfold plausible
  infer_instance

theorem boundFront : ∀ q ∈ choices "A", ∀ j ∈ rightCut,
    (front q).length ≤ j → tests false (front q) (j-(front q).length) → plausible j q := by
  decide +kernel

theorem exactFirst (s : simultaneous pad extend x y) (h : Terms.position y (front q ++ u) i)
    (e : Near (tail d p) u) (hq : q ∈ choices "A") (hd : d ∈ joins) (hp : p ∈ choices "AN") :
    plausible (i+(front q).length) q := by
  have bt := h.1
  rw [List.length_append] at bt
  have sm := (lengths e).1
  have mn := lastSize hd hp
  have bs := firstEnd s (splitPos h).1
  refine boundFront _ hq _ ?_ (by omega) ?_
  · simp only [rightCut,List.mem_cons,List.not_mem_nil,or_false]
    omega
  rw [Nat.add_sub_cancel]
  exact Grammar.lowerBand s (splitPos h).1

def brief (j : Nat) (d : String) (p : Expr) :=
  let t := d.toList ++ p.1.toList
  j+(tail d p).length ≤ 33 ∧ tests false t j

instance (j : Nat) (d : String) (p : Expr) : Decidable (brief j d p) := by
  unfold brief
  infer_instance

def laterList : List (Nat × String × Expr) :=
  [(21,"PLUS","ONE",false),(22,"AND","ONE",false),
   (22,"PLUS","AN",false),(22,"PLUS","ONE",false)]

theorem checkedEnd : ∀ p ∈ choices "AN", ∀ j ∈ [21,22,23,24], ∀ d ∈ joins,
    brief j d p → (j,d,p) ∈ laterList := by decide +kernel

end Zodiac.Forward
