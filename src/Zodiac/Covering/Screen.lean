import Zodiac.Covering.Links

namespace Zodiac.Covering

open Rotation Catalog Clues Partial Multiplicity

variable {k j : Key Char} {p : Spot} {m : Mask}

def consistent (m : Mask) := m.all fun x => m.lookup x.1 == some x.2

theorem lookup_match (h : Matches j m) {s a : Char} (mem : (s,a) ∈ m) :
    m.lookup s = some a := by
  induction m with
  | nil => simp at mem
  | cons head rest ih =>
    rcases head with ⟨t,b⟩
    by_cases eq : s = t
    · subst t
      have here : j s = b := h (s,b) (by simp)
      have there : j s = a := h (s,a) mem
      simp [List.lookup,here.symm.trans there]
    have tail : (s,a) ∈ rest := by simpa [eq] using mem
    have ok : Matches j rest := fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp [List.lookup,
      show (s == t) = false by simp [eq],ih ok tail]

def possible (p : Spot) :=
  consistent (pins p) && units.all fun a => accepts (bits (fiber (pins p) a))

theorem signs_bound (p : Spot) : signs (pins p) ⊆ glyphs := by
  have sub (n : Nat) (s : Word) : signs ((z32.drop n).zip s) ⊆ glyphs := by
    intro i hi
    obtain ⟨a,h⟩ := sign_iff.mp hi
    exact domain.2.2.2.2.2.1 (List.mem_of_mem_drop (List.of_mem_zip h).1)
  simp only [pins,signs,List.map_append]
  intro i hi
  exact (List.mem_append.mp hi).elim (fun h => sub _ _ h) (fun h => sub _ _ h)

theorem ready (h : Works k p) : Sound k ∧ Supports k (pins p) ∧ possible p := by
  obtain ⟨j,eq,valid,cyclesOk,upper⟩ := h
  have yes := linked eq cyclesOk (signs_bound p) valid
  refine ⟨original eq cyclesOk upper,yes,?_⟩
  rw [possible,Bool.and_eq_true]
  refine ⟨?_,List.all_eq_true.mpr ?_⟩
  · apply List.all_eq_true.mpr
    rintro ⟨i,a⟩ mem
    exact beq_iff_eq.mpr (lookup_match valid mem)
  intro a ha
  obtain ⟨c,hc,sub⟩ := yes.2 a ha
  exact accepts_iff.mpr ⟨c,hc,fun i hi => sub (List.mem_append_right _ hi)⟩

def blank (p : Spot) :=
  units.all fun a => (fiber (pins p) a).any fun i => !(inner.contains i)

theorem sealed : ∀ c ∈ cycles, ∀ i ∈ "AN0M".toList, i ∈ c → c ⊆ inner := by
  decide +kernel

theorem quiet (h : Supports k (pins p)) (empty : blank p) : Avoids k := by
  intro i hi bad
  obtain ⟨x,hx,absent⟩ := List.any_eq_true.mp (List.all_eq_true.mp empty _ bad)
  obtain ⟨c,hc,sub⟩ := h.2 _ bad
  have mem : i ∈ inner := (show "AN0M".toList ⊆ inner by decide +kernel) hi
  have use := sealed c hc i hi (sub (List.mem_append_left _ (group_iff.mpr ⟨mem,rfl⟩)))
  have seen := use (sub (List.mem_append_right _ hx))
  simp [seen] at absent

end Zodiac.Covering
