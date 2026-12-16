import Zodiac.Window.Necessary

namespace Zodiac.Window

open Rotation Runs Counting

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {x v : Word}

theorem locked (one : fits k (small pad)) (two : fits k (large pad))
    (c : Char) (hc : c ∈ ['C','9','O']) : small pad (k c) = large pad (k c) := by
  have loop : ¬ (project k (k c) z32).Nodup := by
    intro nd
    have bad : (retain [c,c] (project k (k c) z32)).Nodup := nd.sublist List.filter_sublist
    rw [prune rfl rfl] at bad
    have seen : ∀ a ∈ ['C','9','O'], ¬ (retain [a,a] z32).Nodup := by decide +kernel
    exact seen _ hc bad
  obtain ⟨u,nu,lu,_,hu⟩ := one (k c)
  obtain ⟨v,nv,lv,_,hv⟩ := two (k c)
  obtain ⟨-,su⟩ := closedWheel nu hu loop
  obtain ⟨-,sv⟩ := closedWheel nv hv loop
  have p := nu.length_le_of_subset (fun _ h => mem_fragment hv (su h))
  have q := nv.length_le_of_subset (fun _ h => mem_fragment hu (sv h))
  omega

theorem freeO (hw : witness k extend x) (h : fits k p) :
    k 'O' ∉ (signs.map k).take 6 := by
  have all : ∀ c ∈ "CN0KEz".toList, c ∈ z13 ++ z32 ∧ blocked 'O' c := by decide +kernel
  have avoid (c : Char) (hc : c ∈ "CN0KEz".toList) : k 'O' ≠ k c :=
    longSeparation (asReduced hw.2.1 h) (all c hc).1 (all c hc).2
  have eq : k 'A' = k 'C' := hw.2.2.1.2.2 0 (by cases extend <;> decide +kernel)
  change k 'O' ∉ [k 'A',k 'N',k '0',k 'K',k 'E',k 'z']
  simp [eq,avoid 'C' (by decide +kernel),avoid 'N' (by decide +kernel),avoid '0' (by decide +kernel),
    avoid 'K' (by decide +kernel),avoid 'E' (by decide +kernel),avoid 'z' (by decide +kernel)]

theorem necessity (hw : witness k extend x) (one : fits k (small pad)) (two : fits k (large pad)) :
    strict pad extend (signs.map k) := by
  have eq : k 'A' = k 'C' := hw.2.2.1.2.2 0 (by cases extend <;> decide +kernel)
  have a := allowed pad _ (hw.1 'A' (by decide +kernel))
  have o := allowed pad _ (hw.1 'O' (by decide +kernel))
  refine ⟨needed hw hw one two,?_,?_⟩
  · have enough : 2 ≤ small pad (k 'A') := double one (by decide +kernel) (by decide +kernel)
      (by decide +kernel) eq
    have good := a.2.2.2.mpr ⟨enough,by rw [eq]; exact locked one two 'C' (by simp)⟩
    change [k 'A'] ⊆ long
    simpa using good
  rintro ⟨taken,rest⟩
  have fixedO := locked one two 'O' (by simp)
  have pos := available one 'O' (by decide +kernel)
  by_cases sing : small pad (k 'O') = 1
  · obtain ⟨c,hc,h⟩ := List.mem_map.mp (taken (o.2.2.1.mpr ⟨sing,by omega⟩))
    have diff : ∀ c ∈ signs, 'O' ≠ c := by decide +kernel
    have high := double one (by decide +kernel) (List.mem_append_left _ ((signsSeen c).mp hc))
      (diff c hc) h.symm
    omega
  exact freeO hw one (rest (o.2.2.2.mpr ⟨by omega,fixedO⟩))

theorem fixedUpper : fixed pad extend x → accepts (strict pad extend) x := by
  rintro ⟨k,hw,one,two⟩
  exact ⟨k,necessity hw one two,hw.2.2.2⟩

end Zodiac.Window
