import Zodiac.Ends.Hidden

namespace Zodiac.Ends

open Rotation Marginal Counting Profiles Intervals

theorem matchAll (r : Nat) (xs : Cells) (ys : Word) (h : xs.length = ys.length) :
    ((xs.zip ys).filter (hit r)).length = xs.length ↔ ys = xs.map (offset r) := by
  induction xs generalizing ys with
  | nil =>
    have f : ys = [] := List.length_eq_zero_iff.mp h.symm
    simp [f]
  | cons a rest ih =>
    cases ys with
    | nil => contradiction
    | cons c cs =>
      have len := Nat.succ.inj h
      rw [List.zip_cons_cons,List.filter_cons]
      by_cases e : offset r a = c
      · subst c
        simp [hit,List.length_cons,ih cs len]
      · have less := List.length_filter_le (hit r) (rest.zip cs)
        rw [List.length_zip,len,Nat.min_self] at less
        have ne : ((rest.zip cs).filter (hit r)).length ≠ rest.length+1 := by omega
        simp only [hit,beq_eq_false_iff_ne.mpr e,List.length_cons,List.map_cons,List.cons.injEq]
        exact iff_of_false ne (fun k => e k.1.symm)

theorem special : ∀ r ∈ List.range 13, (fixedSigns.filter (hit r)).length =
    if r = 5 ∨ r = 6 then 1 else 0 := by
  decide +kernel

theorem fitting (p : Layout) (h : admissible p) (r : Nat) (hr : r ∈ List.range 13) :
    fits p r ≤ 4 ∧ (4 ≤ fits p r ↔ (r = 5 ∨ r = 6) ∧ p = projected p.1 r) := by
  have a : p.1.length = 3 := h.1.2
  have b : p.2.length = 3 := h.2.2.2
  have all := matchAll r p.1 p.2 (a.trans b.symm)
  have le := List.length_filter_le (hit r) (p.1.zip p.2)
  have w : p = projected p.1 r ↔ p.2 = p.1.map (offset r) :=
    ⟨fun k => congrArg Prod.snd k,fun k => Prod.ext rfl k⟩
  rw [a] at all
  rw [List.length_zip,a,b,Nat.min_self] at le
  rw [fits,markedCells,List.filter_append,List.length_append,special _ hr,w,←all]
  split <;> omega

def ready (s : Word) := decide (s ⊆ capitals ∧ s.Nodup ∧ s.length = 3)

def group (r : Nat) := (panels.filter (fun s => ready (s.map (offset r)))).map (fun s => projected s r)
def joined := group 5 ++ group 6

theorem groupIff (r : Nat) (p : Layout) :
    p ∈ group r ↔ admissible p ∧ p = projected p.1 r := by
  rw [group,List.mem_map]
  constructor
  · rintro ⟨s,hs,rfl⟩
    rw [List.mem_filter,panelMem] at hs
    refine ⟨⟨hs.1,?_⟩,rfl⟩
    unfold selection
    exact of_decide_eq_true hs.2
  · rintro ⟨h,e⟩
    refine ⟨p.1,List.mem_filter.mpr ⟨panelMem.mpr h.1,?_⟩,e.symm⟩
    have c := h.2
    rw [e] at c
    unfold selection at c
    exact decide_eq_true c

theorem groupND (r : Nat) : (group r).Nodup :=
  ndMap (panelsNd.filter _) (fun _ _ _ _ h => congrArg Prod.fst h)

theorem joinedIff (p : Layout) : p ∈ joined ↔ admissible p ∧ aligns p := by
  rw [joined,List.mem_append,groupIff,groupIff]
  constructor
  · rintro (⟨h,e⟩ | ⟨h,e⟩)
    · exact ⟨h,5,by decide +kernel,((fitting p h 5 (by decide +kernel)).2).mpr ⟨.inl rfl,e⟩⟩
    · exact ⟨h,6,by decide +kernel,((fitting p h 6 (by decide +kernel)).2).mpr ⟨.inr rfl,e⟩⟩
  · rintro ⟨h,r,hr,k⟩
    obtain ⟨e,eq⟩ := (fitting _ h _ hr).2.mp k
    rcases e with rfl|rfl
    · exact .inl ⟨h,eq⟩
    · exact .inr ⟨h,eq⟩

end Zodiac.Ends
