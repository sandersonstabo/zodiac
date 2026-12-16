import Zodiac.Turns.Path
import Zodiac.Turns.Four

namespace Zodiac.Turns

open Rotation Clues Partial Covering

def first (p : Spot) := p.1 = 5 ∧ 15 ≤ p.2 ∧ p.2 ≤ 23 ∧ ('[','I') ∈ pins p

def last (p : Spot) := p.1 = 24 ∧ ('E','I') ∈ pins p ∧ 2 ≤ (extra p 'A').length ∧
    (('J','N') ∈ pins p ∨ ('|','N') ∈ pins p ∨ ('O','I') ∈ pins p ∨ p.2 ∈ [11,12,15,16,17,18])

def bound (p : Spot) := (extra p 'A').length + (extra p 'N').length + 1

def obstruction (p : Spot) :=
  5 ≤ bound p ∨ 4 ≤ bound p ∧ (('E','N') ∈ pins p ∨ ('O','N') ∈ pins p)

instance (p : Spot) : Decidable (first p) := by unfold first; infer_instance
instance (p : Spot) : Decidable (last p) := by unfold last; infer_instance
instance (p : Spot) : Decidable (obstruction p) := by unfold obstruction; infer_instance

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem splitPins : ∀ p ∈ Anchors.viableSpots, obstruction p ∨ first p ∨ last p := by decide +kernel

theorem group {w : Schedule} {x y : Char} {p : Spot} (h : Exact w x y p) :
    (extra p 'A').length ≤ skips w 'A' z13 ∧
    (extra p 'N').length + 1 ≤ skips w 'N' z13 ∧
    (w.key 'E' = 'N' → (extra p 'N').length + 2 ≤ skips w 'N' z13) ∧
    (jump (wheel w 'N') 'z' 'M' + (extra p 'N').length + 1 ≤ skips w 'N' z13) := by
  obtain ⟨ha,hn,_⟩ := fresh h
  obtain ⟨pa,pn⟩ := paths h
  have a := extend h ha ((by decide +kernel : ∀ s ∈ pathsA, s.eraseDups.Nodup) _ pa)
  have n := extend h hn ((by decide +kernel : ∀ s ∈ pathsN, s.eraseDups.Nodup) _ pn)
  have v := earlyA (wheel w 'A') _ pa
  have u := earlyN (wheel w 'N') _ pn
  unfold skips
  refine ⟨by omega,by omega,?_⟩
  have backM := back (wheel w 'N') 'M'
  have backHook := twice (wheel w 'N') 'M' '['
  have hasE (hE : w.key 'E' = 'N') : 'E' ∈ project w.key 'N' z13 :=
    List.mem_filter.mpr ⟨by decide +kernel,decide_eq_true hE⟩
  have shapes : pathsN = [['z','M','M'],['E','z','M','M'],['z','M','[','M'],['E','z','M','[','M']] :=
    by decide +kernel
  simp only [shapes,List.mem_cons,List.not_mem_nil,or_false] at pn
  clear u a v pa
  rcases pn with e | e | e | e <;> rw [e] at n hasE ⊢ <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false,gaps,List.sum_cons,List.sum_nil] at hasE ⊢
  · change 2 + _ ≤ (wheel w 'N').length at n
    exact ⟨fun t => (by have ht := hasE t; simp at ht),by omega⟩
  · change 3 + _ ≤ (wheel w 'N').length at n
    exact ⟨fun _ => by omega,by omega⟩
  · change 3 + _ ≤ (wheel w 'N').length at n
    exact ⟨fun t => (by have ht := hasE t; simp at ht),by omega⟩
  change 4 + _ ≤ (wheel w 'N').length at n
  exact ⟨fun _ => by omega,by omega⟩

theorem allowance (w : Schedule) :
    skips w 'A' z13 + skips w 'N' z13 + skips w 'O' z13 + skips w 'I' z32 +
    skips w 'N' z32 + skips w 'M' z13 + skips w 'A' z32 + skips w 'S' z32 ≤ both skips w := by
  have order : alphabet = ['A','B','C','D','E','F','G','H','I','J','K','L','M',
    'N','O','P','Q','R','S','T','U','V','W','X','Y','Z'] := by decide +kernel
  simp only [both,order,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem partition {w : Schedule} {x y : Char} {p : Spot} (h : Exact w x y p)
    (cost : both skips w ≤ 4) : first p ∨ last p := by
  have mem := (Anchors.possible p).mp ⟨x,y,h.2.1,w.key,h.2.2⟩
  rcases splitPins p mem with bad | good
  · obtain ⟨a,n,e,_⟩ := group h
    have cap := allowance w
    unfold obstruction bound at bad
    rcases bad with huge | ⟨many,key|key⟩
    · omega
    · specialize e (h.2.2.2 ('E','N') key)
      omega
    have hz : w.key 'z' = 'N' := h.2.2.1 ('z','N') (List.mem_append_left _ (by decide +kernel))
    have fail := repeatForces (a := 'N') h.1 'z' 'O' hz (by decide +kernel) (z32.take 14)
      ⟨z32.drop 14,(List.take_append_drop ..).symm⟩ (by decide +kernel) (by decide +kernel)
      (h.2.2.2 ('O','N') key)
    omega
  exact good

end Zodiac.Turns
