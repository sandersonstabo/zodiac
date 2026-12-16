import Zodiac.Window.Locked
import Zodiac.Runs.Palette

namespace Zodiac.Window

open Rotation Runs Counting

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {x v : Word}

def feasible (k : Key Char) (a : Char) (n : Nat) :=
  ∃ w : Word, w.Nodup ∧ w.length = n ∧
    Fragment w (project k a z13.eraseDups) ∧ Fragment w (project k a z32)

def spanSigns := z32 ++ "N0K".toList
def casual := spanSigns.filter (fun s => !"C9O".toList.contains s)

theorem freeNodup {a : Char} (loose : ∀ s ∈ "C9O".toList, k s ≠ a) :
    (project k a spanSigns).Nodup := by
  have eq : project k a casual = project k a spanSigns := by
    unfold project casual
    rw [List.filter_filter]
    apply List.filter_congr
    intro s _
    by_cases h : s ∈ "C9O".toList
    · simp [loose s h]
    simp at h
    simp [h]
  rw [← eq]
  exact (by decide +kernel : casual.Nodup).sublist List.filter_sublist

theorem tiny (h : simple k) (a : Char) : (project k a z13.eraseDups).length ≤ 1 := by
  have s := (by decide +kernel : z13.eraseDups.Nodup).sublist
    (List.filter_sublist (p := fun c => decide (k c = a)))
  have all (c : Char) (hc : c ∈ project k a z13.eraseDups) : c ∈ z13 ∧ k c = a := by
    obtain ⟨m,e⟩ := List.mem_filter.mp hc
    exact ⟨List.mem_eraseDups.mp m,of_decide_eq_true e⟩
  by_cases empty : project k a z13.eraseDups = []
  · simp [empty]
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ empty
  have sub : project k a z13.eraseDups ⊆ [x] := by
    intro c hc
    exact List.mem_singleton.mpr (h c (all c hc).1 x (all x hx).1 ((all c hc).2.trans (all x hx).2.symm))
  exact s.length_le_of_subset sub

theorem tinyInside {u w : Word} (short : u.length ≤ 1) (sub : u ⊆ w) : u <:+: w := by
  match u with
  | [] => exact List.nil_infix
  | [a] =>
    obtain ⟨x,y,eq⟩ := List.mem_iff_append.mp (sub (by simp : a ∈ [a]))
    exact ⟨x,y,by simp [eq]⟩
  | _::_::_ => simp at short

theorem extendOpen {g u y : Word} {n : Nat} (nd : g.Nodup) (fresh : ∀ c ∈ g, c ∉ unseen)
    (xpart : u <:+: g) (ypart : y <:+: g) (low : g.length ≤ n) (high : n ≤ unseen.length) :
    ∃ w : Word, w.Nodup ∧ w.length = n ∧ Fragment w u ∧ Fragment w y := by
  let tail := unseen.take (n-g.length)
  have ht : tail.Nodup := (List.take_sublist _ _).nodup (by decide +kernel : unseen.Nodup)
  have nw : (g ++ tail).Nodup := List.nodup_append.mpr ⟨nd,ht,by
    rintro a ha _ hb rfl
    exact fresh a ha (List.take_subset _ _ hb)⟩
  have len : (g ++ tail).length = n := by
    rw [List.length_append,show tail.length = n-g.length from List.length_take_of_le (by omega)]
    omega
  have left : g <:+: copies (g ++ tail) 1 := ⟨[],tail,by simp [copies]⟩
  exact ⟨_,nw,len,⟨1,xpart.trans left⟩,1,ypart.trans left⟩

theorem openLetter (s : simple k) {a : Char} (loose : ∀ t ∈ "C9O".toList, k t ≠ a)
    {u : Word} (cover : ∀ c ∈ spanSigns, k c = a → c ∈ u)
    {n : Nat} (low : (u.map k).count a ≤ n) (high : n ≤ unseen.length) : feasible k a n := by
  have nd := freeNodup loose
  apply extendOpen (g := project k a spanSigns) nd _ _ _ _ high
  · intro c hc
    have all : ∀ t ∈ spanSigns, t ∉ unseen := by decide +kernel
    exact all c (List.mem_filter.mp hc).1
  · apply tinyInside (tiny s _)
    intro c hc
    obtain ⟨mem,eq⟩ := List.mem_filter.mp hc
    have complete : z13.eraseDups ⊆ spanSigns := by decide +kernel
    exact List.mem_filter.mpr ⟨complete mem,eq⟩
  · simp only [spanSigns,project,List.filter_append]
    exact List.infix_append_left
  · have left : project k a spanSigns ⊆ project k a u := by
      intro c hc
      obtain ⟨mem,eq⟩ := List.mem_filter.mp hc
      exact List.mem_filter.mpr ⟨cover _ mem (of_decide_eq_true eq),eq⟩
    apply Nat.le_trans (nd.length_le_of_subset left)
    rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter] at low
    apply Nat.le_trans _ low
    apply Nat.le_of_eq
    apply congrArg List.length
    apply List.filter_congr
    intro c _
    by_cases eq : k c = a <;> simp [eq]

end Zodiac.Window
