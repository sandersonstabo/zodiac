import Zodiac.Distance.Statements
import Zodiac.Symmetry.Rigidity

namespace Zodiac.Distance

open Rotation Orders Symmetry Counting

variable {s t : Word}

theorem recover (hs : same s z13) (h : One s t) : ∃ f : Key Char, t.map f = s := by
  have a : 'A' ∈ old := by decide +kernel
  obtain ⟨k,_,eq⟩ := h _ a _ a (by decide +kernel)
  have identity : probe 'A' 'A' = paint := by funext i; simp [probe]; split <;> simp_all
  rw [identity] at eq
  refine ⟨unpaint ∘ k,?_⟩
  rw [← List.map_map,eq,List.map_map]
  simpa only [List.map_id] using List.map_congr_left (f := unpaint ∘ paint) (g := id)
    (fun c hc => decode c (inOld.mpr (hs.1 hc)))

theorem complete : Complete := by
  intro s t hs ht
  constructor
  · intro checks w
    obtain ⟨f,rfl⟩ := recover hs checks
    have oldMap (x : Char) (hx : x ∈ old) : f x ∈ old :=
      inOld.mpr (hs.1 (List.mem_map_of_mem (ht.2 (inOld.mp hx))))
    rintro ⟨k,⟨upper,solo⟩,rfl⟩
    refine ⟨k ∘ f,⟨fun _ hx => upper _ (inOld.mp (oldMap _ (inOld.mpr hx))),rules.mpr ?_⟩,
      by rw [List.map_map]⟩
    intro a ha b hb eq
    have allowed := rules.mp solo _ (oldMap a ha) _ (oldMap b hb) eq
    obtain ⟨j,ok,hj⟩ := checks _ (oldMap a ha) _ (oldMap b hb) allowed
    rw [List.map_map,List.map_inj_left] at hj
    apply rules.mp ok.2 _ ha _ hb
    rw [hj a (ht.2 (inOld.mp ha)),hj b (ht.2 (inOld.mp hb))]
    simp [probe]
  intro sub a ha b hb allowed
  exact sub _ ⟨_,works (tests.2.2 a ha b hb allowed) _,rfl⟩

theorem failures (hs : same s z13) (ht : same t z13) (ne : s ≠ t) (other : s.map flip ≠ t) :
    ¬One s t ∨ ¬One t s := by
  apply Classical.or_iff_not_imp_left.mpr
  intro pass rev
  have left := (complete s t hs ht).mp (Classical.byContradiction pass)
  have right := (complete t s ht hs).mp rev
  have eq := (rigidity s t hs ht .alone).mp fun w => ⟨left w,right w⟩
  exact other (eq.resolve_left ne).2

end Zodiac.Distance
