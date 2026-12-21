import Zodiac.Edges.Witness
import Zodiac.Edges.Necessary

namespace Zodiac.Edges

open Rotation Overlap Transfer Correction
open Inverse (atPos)
open LastRow (orient)
open Forward (Near fill change clean)
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000
set_option synthInstance.maxSize 4096

variable {w u v t x y z : Word} {a b c : Char} {k : Key Char} {i j n : Nat}
variable {e : Outer} {f : Inner} {g : Cuts} {m : Reading} {r : Action} {s : Char}

def restricted (k : Key Char) (x : Word) :=
  ∀ a ∈ x, k a ∈ Partial.alphabet

theorem cycles (p : loop v k x) (l : restricted k v) (s : restricted k x) : joint x v k := by
  intro a
  by_cases z : a ∈ Partial.alphabet
  · obtain ⟨n,f,t⟩ := p _ z
    exact ⟨_,n,⟨4,f⟩,⟨4,t⟩⟩
  have none (u : Word) (q : restricted k u) : project k a u = [] := by
    rw [project,List.filter_eq_nil_iff]
    intro c f
    have t : k c ≠ a := fun i => z (i ▸ q _ f)
    simp [t]
  rw [none x s,none v l]
  exact ⟨[],.nil,⟨0,List.nil_infix⟩,⟨0,List.nil_infix⟩⟩

theorem without (p : joint x v k) : joint [] v k := by
  intro a
  obtain ⟨c,n,_,y⟩ := p a
  exact ⟨c,n,⟨0,List.nil_infix⟩,y⟩

theorem weaken (h : strong m u x) : weak m u z13 ∧ weak m u x ∧ weak m u [] := by
  obtain ⟨v,k,_,r,s,t⟩ := h
  exact ⟨⟨v,k,r,s⟩,⟨v,k,r,t⟩,⟨v,k,r,without s⟩⟩

theorem enough (l : g ∈ gaps) (h : enoughAt e f g m) :
    weak m (layout e f g) [] ∧ (goal e f g m true = true → strong m (layout e f g) (short e f)) := by
  let v := witness m (places e g) (layout e f g)
  let k := key v (word m)
  have q : target m (layout e f g) v k := ⟨editsOnly (sitesFor l) _,h.1⟩
  obtain ⟨_,a,p⟩ := h
  have al : Runs.alphabetic k := by
    intro b j
    exact a _ (List.mem_append_left _ (List.mem_append_left _ j))
  have typed : restricted k v :=
    fun _ j => a _ (List.mem_append_left _ (List.mem_append_right _ j))
  split at p
  · have t : strong m (layout e f g) (short e f) :=
      ⟨v,k,al,q,cycles p.1 typed (fun _ j => al _ (List.mem_append_left _ j)),
        cycles p.2 typed (fun _ j => a _ (List.mem_append_right _ j))⟩
    exact ⟨(weaken t).2.2,fun _ => t⟩
  exact ⟨⟨v,k,q,cycles p typed (by simp [restricted])⟩,fun r => by contradiction⟩

theorem alone (h : goal e f g m true = true) : goal e f g m false = true := by
  simp only [goal,expected,Bool.and_eq_true] at h ⊢
  refine ⟨h.1,?_⟩
  have l := h.2
  split
  · rename_i s
    simp [s,regionFits,start] at l ⊢
    grind
  rename_i s
  rwa [ite_eq_right s] at l

end Zodiac.Edges
