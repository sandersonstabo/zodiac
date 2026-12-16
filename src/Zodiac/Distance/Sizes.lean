import Zodiac.Distance.Extend

namespace Zodiac.Distance

open Rotation Orders Symmetry Counting

variable {α : Type} {P Q : α → Prop} {m n : Nat}

theorem of_size (h : Size P n) (mn : m ≤ n) (sub : ∀ x, P x → Q x) : AtLeast Q m := by
  obtain ⟨xs,nd,rfl,all⟩ := h
  exact ⟨xs,nd,mn,fun x hx => sub _ ((all _).mp hx)⟩

theorem compare (h : Size P n) (bound : AtLeast P m) : m ≤ n := by
  obtain ⟨xs,_,rfl,all⟩ := h
  obtain ⟨ys,nd,le,sub⟩ := bound
  exact Nat.le_trans le (nd.length_le_of_subset fun _ hy => (all _).mpr (sub _ hy))

theorem opposite (a : Size P n) (b : Size Q n) (t : AtLeast (fun x => Q x ∧ ¬P x) m) :
    AtLeast (fun x => P x ∧ ¬Q x) m := by
  classical
  obtain ⟨xs,nd,eq,all⟩ := a
  have shared : Size (fun x => P x ∧ Q x) (xs.filter (fun x => decide (Q x))).length :=
    ⟨_,List.filter_sublist.nodup nd,rfl,by simp [all]⟩
  have size := b.diff shared (fun _ h => h.2)
  have lower := compare (size.transport (Q := fun x => Q x ∧ ¬P x) (by intro x; grind)) t
  have left := (show Size P n from ⟨xs,nd,eq,all⟩).diff shared (fun _ h => h.1)
  exact of_size left lower (by intro x; grind)

theorem monotone (le : m ≤ n) (h : AtLeast P n) : AtLeast P m := by
  obtain ⟨xs,nd,bound,ok⟩ := h
  exact ⟨xs,nd,Nat.le_trans le bound,ok⟩

variable {s t : Word}

theorem many (hs : same s z13) (ht : same t z13) (fails : ¬One s t) :
    AtLeast (missing s t Shared) 3315312000 ∧ AtLeast (missing s t Panel.Eligible) 98017920 := by
  have witness : ∃ a ∈ old, ∃ b ∈ old, edge a b = false ∧
      ¬Draw t (admits .alone) (s.map (probe a b)) := by
    apply Classical.byContradiction
    intro no
    exact fails fun a ha b hb hf =>
      Classical.byContradiction fun bad => no ⟨a,ha,b,hb,hf,bad⟩
  obtain ⟨a,ha,b,hb,legal,excluded⟩ := witness
  let k := probe a b
  have known : Shared k := works (tests.2.2 a ha b hb legal) .joint
  have reject (pool : Word) (j : Key Char) (bound : injects (colors k) pool j)
      (h : Draw t Shared ((s.map k).map j)) : False := by
    obtain ⟨f,⟨upper,existsKey⟩,eq⟩ := h
    exact excluded (restore hs ht known.1 bound ⟨f,⟨upper,(necessary existsKey).1⟩,eq⟩)
  obtain ⟨unique,length⟩ := options a ha b hb
  constructor
  · have nd : Partial.alphabet.Nodup := by decide +kernel
    have count := (fixed _ _ (palette hs k) _ _).mpr (labelings _ _ unique nd)
    have lower : 3315312000 ≤ falling Partial.alphabet.length (colors k).length := by
      rcases length with seven|eight
      · rw [show (colors k).length = 7 from seven]; decide +kernel
      rw [show (colors k).length = 8 from eight]; decide +kernel
    apply of_size count lower
    rintro _ ⟨j,bound,rfl⟩
    exact ⟨⟨_,lift known bound (fun _ h => h),by rw [List.map_map]⟩,reject _ _ bound⟩
  have nd : Panel.outer.Nodup := by decide +kernel
  have count := (fixed _ _ (palette hs k) _ _).mpr (labelings _ _ unique nd)
  have lower : 98017920 ≤ falling Panel.outer.length (colors k).length := by
    rcases length with seven|eight
    · rw [show (colors k).length = 7 from seven]; decide +kernel
    rw [show (colors k).length = 8 from eight]; decide +kernel
  apply of_size count lower
  rintro _ ⟨j,bound,rfl⟩
  refine ⟨⟨_,outside known bound,by rw [List.map_map]⟩,?_⟩
  rintro ⟨g,hg,eq⟩
  exact reject _ _ bound ⟨g,Orders.subset hg,eq⟩

end Zodiac.Distance
