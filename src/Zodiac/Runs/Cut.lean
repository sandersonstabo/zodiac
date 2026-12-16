import Zodiac.Runs.Breaks

namespace Zodiac.Runs

open Rotation

variable {α : Type} [DecidableEq α] {k : Key α} {a : α} {t : Nat} {short : Bool}

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 2048

theorem prune {u v : Char} (p : k u = a) (q : k v = a) (w : Word) :
    retain [u,v] (project k a w) = retain [u,v] w := by
  unfold retain project
  rw [List.filter_filter]
  apply List.filter_congr
  intro c _
  by_cases mem : c ∈ [u,v]
  · have e : k c = a := by
      simp at mem
      rcases mem with rfl | rfl <;> assumption
    simp [e]
  · simp [mem]

theorem ban (h : regularExcept k a) {u v : Char} (unequal : k u ≠ a)
    (seen : v ∈ z13 ++ z32) (bad : forbidden u v) : k u ≠ k v := by
  intro same
  have er (w : Word) := prune (rfl : k u = k u) same.symm w
  have all : Common (retain [u,v] z13) (retain [u,v] z32) :=
    er z13 ▸ er z32 ▸ filter_common (fun c => [u,v].contains c) (h _ unequal)
  exact bad.1 (doubled all bad.2 (by simpa [retain] using seen)).symm

theorem exposed {u v : Char} {x y : Word} (h : release k a x y t)
    (p : k u = a) (q : k v = a) :
    ∃ c, c.Nodup ∧ Fragment c (retain [u,v] (x.take t)) ∧
      Fragment c (retain [u,v] (x.drop t)) ∧ Fragment c (retain [u,v] y) := by
  obtain ⟨c,nd,l,r,b⟩ := h
  let f := fun s => [u,v].contains s
  exact ⟨c.filter f,nd.sublist List.filter_sublist,prune p q _ ▸ filter_fragment f l,
    prune p q _ ▸ filter_fragment f r,prune p q _ ▸ filter_fragment f b⟩

theorem separation {b : Char} (seen : b ∈ z32) : forbidden '0' b := by
  have all : ∀ c ∈ z32, forbidden '0' c := by decide +kernel
  exact all b seen

theorem exceptional (h : regularExcept k a) {b : Char} (seen : b ∈ z32)
    (same : k '0' = k b) : k '0' = a := by
  by_cases eq : k '0' = a
  · exact eq
  exact (ban h eq (List.mem_append_right _ seen) (separation seen) same).elim

theorem neverLong (h : release k a z32 z13 t) {b : Char} (seen : b ∈ z32)
    (p : k '0' = a) (q : k b = a) : False := by
  obtain ⟨c,nd,l,r,both⟩ := exposed h p q
  have all : ∀ v ∈ z32, List.IsInfix ['0','0'] (retain ['0',v] z13) := by decide +kernel
  have occurs : b ∈ z32.take t ++ z32.drop t := by simpa only [List.take_append_drop]
  apply (separation seen).1
  symm
  rcases List.mem_append.mp occurs with first|last
  · exact doubled ⟨c,nd,both,l⟩ (.inl (all _ seen)) (.inr (by simp [retain,first]))
  exact doubled ⟨c,nd,both,r⟩ (.inl (all _ seen)) (.inr (by simp [retain,last]))

theorem onlyGap (h : reset k a short t) {b : Char} (seen : b ∈ z32)
    (same : k '0' = k b) : a = k '0' ∧ short = true ∧ b = 'M' ∧ (t = 5 ∨ t = 6) := by
  have p := exceptional h.1 seen same
  have q := same.symm.trans p
  obtain ⟨reg,cut⟩ := h
  cases short with
  | false => exact (neverLong cut.2 seen p q).elim
  | true =>
    change t ≤ 13 ∧ release k a z13 z32 t at cut
    obtain ⟨c,nd,l,r,y⟩ := exposed cut.2 p q
    have present : b ∈ retain ['0',b] z32 := by simp [retain,seen]
    have all : ∀ v ∈ z32.eraseDups, ∀ i ∈ List.range 14,
        (v = 'M' ∧ (i = 5 ∨ i = 6)) ∨
        List.IsInfix ['0','0'] (retain ['0',v] (z13.take i)) ∨
        List.IsInfix ['0','0'] (retain ['0',v] (z13.drop i)) := by decide +kernel
    rcases all b (List.mem_eraseDups.mpr seen) t (List.mem_range.mpr (by omega)) with ok|bad|bad
    · exact ⟨p.symm,rfl,ok⟩
    · exact ((separation seen).1 (doubled ⟨c,nd,l,y⟩ (.inl bad) (.inr present)).symm).elim
    exact ((separation seen).1 (doubled ⟨c,nd,r,y⟩ (.inl bad) (.inr present)).symm).elim

end Zodiac.Runs
