import Zodiac.Emission.Alignment
import Zodiac.Emission.Matching
import Zodiac.Inventory.Capacity

namespace Zodiac.Emission

open Counting

theorem outside {w : Wheel} (h : w.Bounded) (d : Nat) (hd : d < w.size) :
    d ∉ w.excluded ↔ ∀ a ∈ w.residual, (a+d)%w.size ∉ w.used := by
  rw [Wheel.excluded,List.mem_eraseDups]
  constructor
  · intro absent a ha hb
    apply absent
    apply List.mem_flatMap.mpr
    refine ⟨a,ha,List.mem_map.mpr ⟨_,hb,?_⟩⟩
    exact ((aSlot _ _ _ (h.2.2.1 a ha) (h.2.2.2 _ hb) d hd).mp rfl).symm
  · intro rest bad
    obtain ⟨a,ha,inside⟩ := List.mem_flatMap.mp bad
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp inside
    have atB := (aSlot _ _ _ (h.2.2.1 a ha) (h.2.2.2 b hb) d hd).mpr eq.symm
    exact rest a ha (atB.symm ▸ hb)

theorem excludedBound (w : Wheel) (h : w.Bounded) (d : Nat) (hd : d ∈ w.excluded) : d < w.size := by
  obtain ⟨_,_,mem⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hd)
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  exact Nat.mod_lt _ h.1

theorem noLinks (w : Wheel) (h : w.Bounded) (empty : w.links = []) : Size w.legal w.ways := by
  have allD : Size (fun d => d < w.size) w.size :=
    ⟨List.range w.size,List.nodup_range,List.length_range,fun _ => List.mem_range⟩
  have exc : Size (fun d => d ∈ w.excluded) w.excluded.length :=
    ⟨w.excluded,Inventory.without_duplicates _,rfl,fun _ => Iff.rfl⟩
  rw [Wheel.ways,empty]
  apply (allD.diff exc (excludedBound w h)).transport
  intro d
  simp only [Wheel.legal,empty,List.not_mem_nil,false_implies,implies_true,true_and]
  exact and_congr_right (outside h d)

theorem anchored (w : Wheel) (h : w.Bounded) (a b : Nat) (rest : List (Nat × Nat))
    (e : w.links = (a,b)::rest) (d : Nat) :
    w.legal d ↔ d = offset w.size a b ∧ w.agrees a b rest = true := by
  have bounds := h.2.1
  rw [e] at bounds
  simp only [List.forall_mem_cons] at bounds
  have eq : w.legal d ↔ aligned w.size a b rest d ∧ d ∉ w.excluded := by
    rw [Wheel.legal,e,List.forall_mem_cons,aligned]
    constructor
    · rintro ⟨lt,p,q⟩
      exact ⟨⟨lt,p⟩,(outside h d lt).mpr q⟩
    · rintro ⟨⟨lt,p⟩,q⟩
      exact ⟨lt,p,(outside h d lt).mp q⟩
  rw [eq, bySlot w.size a b rest bounds.1.1 bounds.1.2 bounds.2 d, and_assoc]
  simp only [Wheel.agrees,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,Bool.not_eq_true',
    Bool.eq_false_iff, Ne, List.contains_iff_mem, equalGaps]
  exact and_congr_right fun he => by rw [he]

theorem wheelCount : WheelCount := by
  intro w h
  cases e : w.links with
  | nil => exact noLinks w h e
  | cons p rest =>
    obtain ⟨a,b⟩ := p
    rw [Wheel.ways,e]
    change Size w.legal (if w.agrees a b rest then 1 else 0)
    split
    · next hs =>
      apply (Size.single (offset w.size a b)).transport
      intro d
      rw [anchored w h a b rest e d,and_iff_left hs,eq_comm]
    · next hs =>
      exact Size.empty (fun d hd => hs ((anchored w h a b rest e d).mp hd).2)

theorem combined : Combined := by
  intro ws h
  induction ws with
  | nil =>
    apply (Size.single ([] : List Nat)).transport
    exact fun _ => eq_comm
  | cons w ws ih =>
    have left := wheelCount w (h _ (by simp))
    have right := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    have both := bothCounts left right
    have count := both.image (fun z => z.1::z.2) (by
      rintro ⟨a,as⟩ _ ⟨b,bs⟩ _
      simp)
    rw [List.map_cons,List.prod_cons]
    apply count.transport
    intro ds
    constructor
    · rintro ⟨⟨_,_⟩,ok,rfl⟩
      exact ok
    · intro ok
      cases ds with
      | nil => exact False.elim ok
      | cons d ds => exact ⟨(d,ds),ok,rfl⟩

end Zodiac.Emission
