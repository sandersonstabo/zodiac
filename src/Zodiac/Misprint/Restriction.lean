import Zodiac.Misprint.Screen

namespace Zodiac.Misprint

open Rotation

variable {f : Copy} {k : Key Char} {p : Placement}

theorem single (h : Correct f k p) (hp : layout p) (n : (mistakes f).length = 4) :
    coherent (evidence p) = true := by
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb
  have x := (anchors h hp n a ha).1
  have y := (anchors h hp n b hb).1
  by_cases eq : a.1 = b.1
  · simp [← x,← y,eq]
  · simp [eq]

theorem passes (h : Correct f k p) (hp : layout p) (n : (mistakes f).length = 4) :
    exclusive p = true ∧ (separated (evidence p) (bare p) = true → possible p) := by
  have check := List.all_eq_true.mp certified p (includes hp)
  simp [condition,single h hp n] at check
  exact ⟨check.1,by intro a; simpa [a] using check.2⟩

theorem outside (h : Correct f k p) (hp : layout p) (n : (mistakes f).length = 4) :
    (omitted p).map f = bare p := by
  apply List.map_congr_left
  intro i hi
  obtain ⟨hi,ne⟩ := List.mem_filter.mp hi
  have notexception : ¬exception p i := fun e =>
    bne_iff_ne.mp ne ((of_decide_eq_true (List.all_eq_true.mp (passes h hp n).1 i hi)) e)
  apply Classical.byContradiction
  intro bad
  exact untouched h hp n i hi notexception
    (List.mem_filter.mpr ⟨List.mem_append_right _ hi,bne_iff_ne.mpr bad⟩)

theorem pair_walk (h : Correct f k p) {a b l : Char} (u : k a = l) (v : k b = l) :
    Common (retain [a,b] (short.map f)) (retain [a,b] (long.map f)) := by
  have eq (t : Word) : retain [a,b] (project k l t) = retain [a,b] t := by
    unfold project retain
    rw [List.filter_filter]
    apply List.filter_congr
    intro s _
    by_cases left : s = a
    · simp [left,u]
    by_cases right : s = b
    · simp [right,v]
    simp [left,right]
  rw [← eq (short.map f),← eq (long.map f)]
  exact filter_common (fun s => [a,b].contains s) (h.2 l)

theorem unchanged (h : Correct f k p) (hp : layout p) (n : (mistakes f).length = 4)
    {a b : Char} (u : k a ≠ 'E') (v : k b ≠ 'E') :
    retain [a,b] (long.map f) = retain [a,b] (bare p) := by
  rw [← outside h hp n]
  unfold retain omitted
  rw [List.filter_map,List.filter_map,List.filter_filter]
  apply congrArg (List.map f)
  apply List.filter_congr
  intro i _
  by_cases index : i = eSite p
  · have first : f i ≠ a := fun e => u (e ▸ (index.symm ▸ e_read h))
    have second : f i ≠ b := fun e => v (e ▸ (index.symm ▸ e_read h))
    simp [first,second]
  · simp [index]

theorem necessary (h : Correct f k p) (hp : layout p) (n : (mistakes f).length = 4) :
    possible p := by
  apply (passes h hp n).2
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb
  obtain ⟨u,_⟩ := anchors h hp n a ha
  obtain ⟨v,seen⟩ := anchors h hp n b hb
  by_cases e : a.2 = 'E'
  · simp [e]
  by_cases diff : a.2 = b.2
  case neg => simp [diff]
  by_cases eq : a.1 = b.1
  · simp [eq]
  have walked := pair_walk h u (v.trans diff.symm)
  rw [unchanged h hp n (u ▸ e) (v ▸ (diff ▸ e))] at walked
  have fact : b.1 ∈ retain [a.1,b.1] (short.map f) ∨ b.1 ∈ retain [a.1,b.1] (bare p) := by
    rw [← unchanged h hp n (u ▸ e) (v ▸ (diff ▸ e))]
    simpa [retain,List.map_append] using seen
  have absent : ¬List.IsInfix [a.1,a.1] (retain [a.1,b.1] (bare p)) :=
    fun part => eq (doubled walked (.inr part) fact).symm
  simp [absent]

end Zodiac.Misprint
