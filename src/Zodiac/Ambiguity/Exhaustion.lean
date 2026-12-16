import Zodiac.Ambiguity.Ladder

namespace Zodiac.Ambiguity

open Rotation Runs Counting Window Inverse Terms
open Projection (grows respects selections selectedLength)
open Conjunction (short readOff sequence big)

set_option maxRecDepth 8192
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {ps : List Word} {p : Word} {event : Nat → Bool}

theorem listed (m : a ∈ Forward.options pad) : some a ∈ Conjunction.menu pad :=
  List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,m,rfl⟩)

theorem fromCandidate (f : possible pad extend x a) :
    ∃ v, permitted pad extend v ∧ a ∉ v ∧ shortText v = x := by
  have m := listed f.1
  obtain ⟨k,h,rfl⟩ := (Conjunction.criterion _ _ _ m _).mp f.2
  have p := (reduce f.1).mp (Conjunction.constrained h m)
  exact ⟨(sequence base).map k,p.1,p.2,Conjunction.readKey base k⟩

theorem toCandidate (p : permitted pad extend v) (m : a ∈ Forward.options pad) (no : a ∉ v) :
    possible pad extend (shortText v) a := by
  obtain ⟨k,rfl⟩ := Conjunction.recover (extent p) base
  have t := listed m
  have q := (reduce m).mpr ⟨p,no⟩
  exact ⟨m,(Conjunction.criterion _ _ _ t _).mpr
    ⟨k,Conjunction.completeMenu t q,(Conjunction.readKey base k).symm⟩⟩

theorem exhaustion : Exhaustion := by
  intro pad extend x a h b m
  constructor
  · intro g
    obtain ⟨v,p,n,rfl⟩ := fromCandidate g
    exact fun hc => n ((occurrence (extent p)).mp hc)
  obtain ⟨v,p,_,rfl⟩ := fromCandidate h
  intro no
  exact toCandidate p m (fun hc => no ((occurrence (extent p)).mpr hc))

theorem unique (p : permitted pad extend v) (q : permitted pad extend u) (e : shortText v = shortText u) :
    v = u := Conjunction.unique base (extent p) (extent q) e

theorem availability (h : permitted pad extend v) :
    Size (possible pad extend (shortText v))
      ((Forward.options pad).length - (marked (Forward.options pad) v).length) := by
  have nd : (Forward.options pad).Nodup := by cases pad <;> decide +kernel
  apply ((setSize nd).diff (markedSize (Forward.options pad) h.1) (fun _ ha => ha.2)).transport
  intro a
  constructor
  · exact fun g => toCandidate h g.1 (fun ha => g.2 ⟨ha,g.1⟩)
  intro f
  obtain ⟨u,q,n,e⟩ := fromCandidate f
  obtain rfl := unique q h e
  exact ⟨f.1,fun g => n g.1⟩

end Zodiac.Ambiguity
