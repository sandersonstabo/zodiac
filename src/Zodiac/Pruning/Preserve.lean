import Zodiac.Pruning.Colors
import Zodiac.Pruning.Projection

namespace Zodiac.Pruning

open Rotation Turns Partial

theorem zero (f : Nat → Nat) (law : f 0 = 0) (s : List Nat) (h : s.sum = 0) :
    (s.map f).sum = 0 := by
  induction s with
  | nil => rfl
  | cons i t ih =>
    rw [List.sum_cons] at h
    rw [List.map_cons,List.sum_cons,ih (by omega),show i = 0 by omega,law]

theorem base : ∀ j : Fin 4,
    (project style j whole).Nodup ∧
    project style j z32 ⊆ project style j whole ∧
    (gaps (project style j whole) (project style j z32)).sum = 0 := by decide +kernel

theorem noAdded (f : Nat → Nat) (law : f 0 = 0) (s : Word) (j : Fin 4) :
    penalty f ((project style j whole).filter (remain s)) ((project style j z32).filter (remain s)) = 0 := by
  obtain ⟨nd,sub,fee⟩ := base j
  have less := (costs _ _ nd sub (remain s)).1
  exact zero f law _ (by omega)

theorem empty {u : Word} {k : Key Char} {a : Char} (off : ∀ c ∈ u, k c ≠ a) : project k a u = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c hc
  obtain ⟨inside,v⟩ := List.mem_filter.mp hc
  exact off c inside (of_decide_eq_true v)

theorem newGroup {w : Schedule} {s : Word} {g : Fin 4 → Char} (ok : fresh w s g)
    (j : Fin 4) (u : Word) :
    project (expand w s g).key (g j) u = (project style j u).filter (remain s) := by
  rw [project,project,List.filter_filter]
  apply List.filter_congr
  intro c _
  by_cases inside : c ∈ s
  · simp [expand,inside,remain,(ok.2 j).2 c inside]
  simp [expand,inside,remain,ok.1.eq_iff]

theorem filterRemain (s : Word) (u : Word) (j : Fin 4) :
    (project style j (u.filter (remain s))).filter (remain s) = (project style j u).filter (remain s) := by
  simp only [project,List.filter_filter]
  apply List.filter_congr
  intro c _
  cases remain s c <;> simp

theorem newRing {w : Schedule} {s : Word} {g : Fin 4 → Char} (hs : Assigned w s) (ok : fresh w s g)
    (j : Fin 4) :
    wheel (expand w s g) (g j) = (project style j whole).filter (remain s) := by
  rw [wheel,newGroup ok]
  have old : (project style j w.deck).filter (remain s) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro c hc
    obtain ⟨mem,out⟩ := List.mem_filter.mp hc
    have inside := hs.2.2.2.1 (List.mem_filter.mp mem).1
    simp [remain,inside] at out
  change (project style j (w.deck ++ whole.filter (remain s))).filter (remain s) = _
  rw [show project style j (w.deck ++ whole.filter (remain s)) =
      project style j w.deck ++ project style j (whole.filter (remain s)) from List.filter_append _ _,
    List.filter_append,old,List.nil_append,filterRemain]

theorem newCost {w : Schedule} {s : Word} {g : Fin 4 → Char} (hs : Assigned w s) (ok : fresh w s g)
    (j : Fin 4) (f : Nat → Nat) (law : f 0 = 0) {t : Word} (inside : t ∈ [z13,z32]) :
    cost (expand w s g) f (g j) t = cost w f (g j) (retain s t) := by
  have old : project w.key (g j) (retain s t) = [] :=
    empty fun c hc => (ok.2 j).2 c (by simpa using (List.mem_filter.mp hc).2)
  rw [cost,cost,newRing hs ok,newGroup ok,old]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl|rfl
  · have done : (project style j z13).filter (remain s) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro c hc
      obtain ⟨mem,out⟩ := List.mem_filter.mp hc
      have inS := hs.1 (List.mem_filter.mp mem).1
      simp [remain,inS] at out
    rw [done]
    rfl
  exact noAdded f law s j

end Zodiac.Pruning
