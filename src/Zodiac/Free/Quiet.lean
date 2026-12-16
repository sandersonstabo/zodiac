import Zodiac.Free.Bound

namespace Zodiac.Free

open Rotation Clues Partial Covering Turns Only

def demand (a : Char) := if a = 'I' then 1 else if a = 'N' then 2 else if a = 'S' then 1 else 0

theorem paid (f : Char → Nat) (ge : ∀ a, demand a ≤ f a) (xs : Word) :
    (xs.map demand).sum ≤ (xs.map f).sum ∧
    ((xs.map f).sum ≤ (xs.map demand).sum → ∀ a ∈ xs, f a = demand a) := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    specialize ge a
    simp only [List.map_cons,List.sum_cons]
    refine ⟨by omega,?_⟩
    intro le v hv
    rcases List.mem_cons.mp hv with rfl|inside
    · omega
    exact ih.2 (by omega) _ inside

theorem quiet {w : Schedule} {r : Nat} (h : holds w (r,9)) {a : Char}
    (upper : a ∈ alphabet) (off : a ∉ ['I','N','S']) : skips w a z32 = 0 := by
  let f := fun c => skips w c z13 + skips w c z32
  obtain ⟨_,_,_,_,i,n,s,_⟩ := tight _ _ h
  have ge (c : Char) : demand c ≤ f c := by
    unfold demand f
    split
    · subst c
      omega
    split
    · subst c
      omega
    split
    · subst c
      omega
    omega
  have le : (alphabet.map f).sum ≤ (alphabet.map demand).sum := by
    rw [show (alphabet.map demand).sum = 4 by decide +kernel]
    exact h.2
  have eq := (paid f ge alphabet).2 le a upper
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at off
  simp [f,demand,off.1,off.2.1,off.2.2] at eq
  exact eq.2

theorem noK {w : Schedule} {r : Nat} (h : holds w (r,9)) {c : Char}
    (twice : 2 ≤ z32.count c) : w.key c ≠ 'T' := by
  intro t
  have key := (keys (forced _ _ h.1 h.2).1).2.2.2.2.2.1
  have here := enter h.1.1 (by decide +kernel) key
  have sub : project w.key 'T' z32 ⊆ wheel w 'T' := by
    intro x hx
    obtain ⟨mem,ev⟩ := List.mem_filter.mp hx
    exact enter h.1.1 (List.mem_append_right _ mem) (of_decide_eq_true ev)
  have out : 'K' ∉ project w.key 'T' z32 :=
    fun hm => (by decide +kernel : 'K' ∉ z32) (List.mem_filter.mp hm).1
  have zero := quiet (a := 'T') h (by decide +kernel) (by decide +kernel)
  have nd : (project w.key 'T' z32).Nodup :=
    (increasing here _ sub out zero).imp (by intro a b lt eq; subst b; exact Nat.lt_irrefl _ lt)
  have small := List.nodup_iff_count.mp nd c
  unfold project at small
  rw [List.count_filter (by simp [t])] at small
  omega

theorem late {w : Schedule} {r : Nat} (h : holds w (r,9)) :
    ∀ c ∈ ['E','L','P','W'], w.key c ≠ w.key 'C' := by
  intro c hc eq
  have inside : c ∈ z32 ∧ c ∉ z32.take 26 :=
    (by decide +kernel : ∀ q ∈ ['E','L','P','W'], q ∈ z32 ∧ q ∉ z32.take 26) c hc
  have upper := h.1.1.2.2.2 'C' (by decide +kernel)
  have off : w.key 'C' ∉ ['I','N','S'] := by
    intro on
    have temp := reserveAll h c (List.mem_append_right _ inside.1)
    rw [eq] at temp
    have bad : ¬reserve r c (w.key 'C') := by
      have no : ∀ s ∈ starts, ∀ b ∈ ['E','L','P','W'], ∀ a ∈ ['I','N','S'], ¬reserve s b a := by
        unfold reserve
        decide +kernel
      exact no r (base h).1 c hc _ on
    exact bad temp
  have impossible := quiet h upper off
  have fail := repeatForces h.1.1 c 'C' eq inside.1 (z32.take 26)
    ⟨z32.drop 26,(List.take_append_drop ..).symm⟩ inside.2 (by decide +kernel) rfl
  omega

theorem rule : ExactRule := by
  intro k r
  refine ⟨?_,admit⟩
  rintro ⟨deck,h⟩
  have b := base h
  have fixedE := (keys (forced _ _ h.1 h.2).1).2.1
  have c := late h 'E' (by decide +kernel)
  refine ⟨b.1,h.1.1.2.2.2,b.2,reserveAll h,?_,noK h (by decide +kernel),noK h (by decide +kernel),?_⟩
  · exact fun eq => c (fixedE.trans eq.symm)
  exact fun a ha => late h a (List.mem_cons_of_mem _ ha)

end Zodiac.Free
