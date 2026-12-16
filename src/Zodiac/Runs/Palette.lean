import Zodiac.Runs.Layouts

namespace Zodiac.Runs

open Rotation

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048

variable {g x y labels : Word} {m : Layout} {mix : Bool} {p : SizeProfile}

def older (p : SizeProfile) := p = early ∨ p = late

theorem boundedSize (which : older p) (a : Char) : p a ≤ unseen.length := by
  have check (q : SizeProfile) (l : Word) (eq : ∀ c, q c = l.count c)
      (h : ∀ c ∈ l.eraseDups, q c ≤ unseen.length) : q a ≤ unseen.length := by
    by_cases mem : a ∈ l
    · exact h a (List.mem_eraseDups.mpr mem)
    rw [eq,List.count_eq_zero_of_not_mem mem]
    omega
  rcases which with rfl|rfl
  · exact check early (Lapses.key.map Prod.snd) (fun _ => rfl) (by decide +kernel)
  exact check late (Capacities.later.map Prod.snd) (fun _ => rfl) (by decide +kernel)

theorem completeWheel {n : Nat} (ok : supports g x y) (bound : n ≤ unseen.length)
    (size : holds g n) : ∃ w : Word, w.Nodup ∧ w.length = n ∧ Fragment w x ∧ Fragment w y := by
  obtain ⟨nd,fresh,inside⟩ := ok
  unfold holds at size
  by_cases recurs : closed g = true
  · rw [ite_eq_left recurs] at inside size
    exact ⟨g,nd,size,⟨3,inside.1⟩,3,inside.2⟩
  rw [ite_eq_right recurs] at inside size
  let tail := unseen.take (n-g.length)
  have ht : tail.Nodup := (List.take_sublist _ _).nodup (by decide +kernel : unseen.Nodup)
  have nw : (g ++ tail).Nodup := List.nodup_append.mpr ⟨nd,ht,by
    rintro a ha _ hb rfl
    exact fresh a ha (List.take_subset _ _ hb)⟩
  have len : (g ++ tail).length = n := by
    rw [List.length_append,show tail.length = n-g.length from List.length_take_of_le (by omega)]
    omega
  have prefixPart : g <:+: copies (g ++ tail) 1 := ⟨[],tail,by simp [copies]⟩
  exact ⟨_,nw,len,⟨1,inside.1.trans prefixPart⟩,1,inside.2.trans prefixPart⟩

theorem atIndex {i : Nat} (hi : i < labels.length) : pigment labels i = labels[i] := by
  simp [pigment,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]

theorem available (fit : fitting p (bins m mix) labels) :
    alphabetic (tint m mix labels) := by
  obtain ⟨len,bounds,_⟩ := standard m mix
  obtain ⟨_,alpha,size,_⟩ := fit
  intro c seen
  have hi : number m mix c < labels.length := by rw [size,len]; exact bounds _ seen
  unfold tint
  rw [atIndex hi]
  exact alpha (List.getElem_mem hi)

theorem supplied (which : older p) (fit : fitting p (bins m mix) labels) :
    fullFit (tint m mix labels) p := by
  obtain ⟨len,bounds,cap⟩ := standard m mix
  obtain ⟨nd,_,size,rules⟩ := fit
  intro c
  by_cases present : c ∈ labels
  · obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp present
    have atLabel : ∀ w : Word, w ⊆ z13 ++ z32 →
        project (tint m mix labels) labels[i] w = project (number m mix) i w := by
      intro w hw
      apply List.filter_congr
      intro a ha
      have ni : number m mix a < labels.length := by rw [size,len]; exact bounds _ (hw ha)
      simp [tint,atIndex ni,nd.getElem_inj]
    rw [atLabel _ (fun _ h => List.mem_append_left _ h),atLabel _ (fun _ h => List.mem_append_right _ h)]
    have rule := rules i (List.mem_range.mpr (by omega))
    rw [atIndex hi] at rule
    exact completeWheel (cap _ (List.mem_range.mpr (by omega))) (boundedSize which _) rule
  have empty (w : Word) (hw : w ⊆ z13 ++ z32) : project (tint m mix labels) c w = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a seen
    obtain ⟨ha,h⟩ := List.mem_filter.mp seen
    have ni : number m mix a < labels.length := by rw [size,len]; exact bounds _ (hw ha)
    have eq := of_decide_eq_true h
    unfold tint at eq
    rw [atIndex ni] at eq
    exact present (eq ▸ List.getElem_mem ni)
  rw [empty _ (fun _ h => List.mem_append_left _ h),empty _ (fun _ h => List.mem_append_right _ h)]
  exact completeWheel (g := []) (by decide +kernel) (boundedSize which _) (Nat.zero_le _)

end Zodiac.Runs
