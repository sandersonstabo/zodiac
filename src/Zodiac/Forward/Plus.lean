import Zodiac.Forward.Last

namespace Zodiac.Forward

open Rotation Runs Counting Window Inverse Terms
open Grammar (Expr choices term)

set_option maxRecDepth 8192
set_option maxHeartbeats 94000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend : Bool} {u v w x y z : Word} {i j n : Nat} {a b : Char}
variable {q p : Expr} {d : String}

open Alternatives (partialKey records contains includes)

def restrictions (extend : Bool) (l : Key Char) :=
  (l 'O' ≠ ' ' → l 'O' ≠ l '%') ∧
  (extend = true → l 'W' ≠ ' ' → l 'W' ≠ l 'N')

instance (extend : Bool) (l : Key Char) : Decidable (restrictions extend l) := by
  unfold restrictions
  infer_instance

theorem matching {l : Key Char} (sub : includes l k) (e : k a ≠ k b) :
    l a ≠ ' ' → l a ≠ l b := by
  intro n eq
  have f := (sub a).resolve_left n
  have g := (sub b).resolve_left (eq ▸ n)
  exact e (f.symm.trans (eq.trans g))

theorem separated (s : simultaneous pad extend x y) (h : Terms.position y w i) :
    restrictions extend (partialKey (Alternatives.require i w)) := by
  obtain ⟨k,t,rfl,f,_⟩ := s
  have sub := contains t (records t h)
  constructor
  · exact matching sub (longSeparation (asReduced t.2.1 f) (by decide +kernel) (by decide +kernel))
  intro he
  apply matching sub
  rw [(Inverse.starts t).2.2.2 he]
  exact fun e => (show 'K' ≠ 'N' by decide +kernel)
    (t.2.1 'K' (by decide +kernel) 'N' (by decide +kernel) e)

theorem verifyEnd (pad extend : Bool) : ∀ q ∈ earlier22,
    let n := 22-(front q).length
    restrictions extend (partialKey (Alternatives.require n (plusText q))) →
    eligible pad n (plusText q) → extend = false ∧ (n,q) ∈ plusList := by
  cases extend <;> cases pad <;> decide +kernel

theorem plusMember (h : (i,q) ∈ plusList) : plusForm (i,q) ∈ catalog pad false :=
  List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩)

theorem rightConclusion (s : simultaneous pad extend x y)
    (h : Terms.position y (front q ++ u) i) (e : Near (tail d p) u)
    (hq : q ∈ choices "A") (hd : d ∈ joins) (hp : p ∈ choices "AN") :
    (i,q,d,p,front q ++ u) ∈ catalog pad extend := by
  have a := exactFirst s h e hq hd hp
  have f := forcedTail s (splitPos h).2 e a.1 hd hp
  simp only [Prod.mk.injEq] at f
  obtain ⟨eq,rfl,rfl,rfl⟩ := f
  have m := a.2.2 eq
  have g := verifyEnd pad extend _ m
  simp only [← eq,Nat.add_sub_cancel] at g
  obtain ⟨rfl,x⟩ := g (separated s h) (force s h)
  exact plusMember x

end Zodiac.Forward
