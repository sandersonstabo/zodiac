import Zodiac.Counting.Model

namespace Zodiac.Counting

open Misprint Completion Rotation

abbrev Trial := Placement × Extra

def ordinary : List Trial := survivors.map fun p => (p,[])

def pairs : List (Nat × Nat) :=
  [(11,18),(11,19),(11,20),(12,19),(12,20),(13,20)]

def pair (v : Nat × Nat) : Trial := ((v.1,2),words (v.2,2))

def phrases : List Trial := [(15,23),(16,23)].map fun p => (p,addPhrase)

def trials := ordinary ++ pairs.map pair ++ phrases

def verified (b : Board) (a : Word) :=
  (∀ x ∈ b.repeaters, x ∈ b.text ∧ x ≠ '0') ∧
  (∀ m ∈ b.pinned, m.1 ∈ b.text ∧ m.2 ∈ a ∧ (m.2 = 'E' ↔ m.1 = '0')) ∧
  '0' ∈ b.fixed ∧ b.consistent ∧ b.repeaters.Nodup ∧ b.free.Nodup ∧ b.separate

set_option synthInstance.maxSize 1000

instance (b : Board) (a : Word) : Decidable (verified b a) := by
  unfold verified Board.consistent Board.separate
  infer_instance

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem trialTable : ∀ t ∈ trials, possible t.1 ∧ verified (board t.1 t.2) reduced := by
  decide +kernel

theorem subUpper : reduced ⊆ upper := by
  change ∀ a ∈ reduced, a ∈ upper
  decide +kernel

theorem allowed {t : Trial} (ht : t ∈ trials) {a : Word} (ha : a = upper ∨ a = reduced) :
    (board t.1 t.2).Valid a := by
  obtain ⟨cov,pin,z,un,r,f,ap⟩ := (trialTable _ ht).2
  have mem : reduced ⊆ a := ha.elim (fun eq => eq.symm ▸ subUpper)
    (fun eq => eq.symm ▸ List.Subset.refl _)
  exact ⟨by rcases ha with rfl|rfl <;> decide,mem (by decide),cov,
    fun m hm => ⟨(pin _ hm).1,mem (pin _ hm).2.1,(pin _ hm).2.2⟩,z,un,r,f,ap⟩

theorem ordinaryTrial {p : Placement} (hp : possible p) : (p,[]) ∈ trials := by
  exact List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨p,survivor hp,rfl⟩))

end Zodiac.Counting
