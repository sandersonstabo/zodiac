import Zodiac.Pruning.Preserve

namespace Zodiac.Pruning

open Rotation Turns Partial

theorem oldLetters (w : Schedule) (s : Word) (g : Fin 4 → Char) {a : Char}
    (off : ∀ j, g j ≠ a) (u : Word) :
    project (expand w s g).key a u = project w.key a (retain s u) := by
  rw [project,project,retain,List.filter_filter]
  apply List.filter_congr
  intro c _
  by_cases mem : c ∈ s
  · simp [expand,mem]
  simp [expand,mem,off]

theorem oldRing {w : Schedule} {s : Word} (g : Fin 4 → Char) {a : Char}
    (hs : Assigned w s) (off : ∀ j, g j ≠ a) :
    wheel (expand w s g) a = wheel w a := by
  rw [wheel,oldLetters _ _ _ off]
  have old : w.deck.filter s.contains = w.deck :=
    List.filter_eq_self.mpr fun c hc => by simpa using hs.2.2.2.1 hc
  have added : (whole.filter (remain s)).filter s.contains = [] := by
    rw [List.filter_filter]
    simp [remain]
  simp only [expand,retain,List.filter_append,old,added,List.append_nil]
  rfl

theorem completeFresh {w : Schedule} {s : Word} (hs : Assigned w s)
    (yes : ∃ g, fresh w s g) : Completes w s := by
  obtain ⟨g,ok⟩ := yes
  refine ⟨expand w s g,covered hs ok,agreed w s g,?_⟩
  intro f law a t ht
  by_cases hit : ∃ j, g j = a
  · obtain ⟨j,rfl⟩ := hit
    exact newCost hs ok j f law ht
  have off (j) : g j ≠ a := fun bad => hit ⟨j,bad⟩
  rw [cost,oldRing g hs off,oldLetters _ _ _ off]
  rfl

theorem completion : Completion := fun _ _ hs len => completeFresh hs (choose hs len)

theorem commute (k : Key Char) (a : Char) (s t : Word) :
    project k a (retain s t) = (project k a t).filter s.contains := by
  simp only [project,retain,List.filter_filter]
  apply List.filter_congr
  intro i _
  exact Bool.and_comm _ _

theorem necessary : Necessary := by
  intro u hu s short sub
  obtain ⟨nd,_,all,upper⟩ := hu
  let w : Schedule := ⟨u.key,retain s u.deck⟩
  have valid : Assigned w s := by
    refine ⟨short,sub,nd.sublist List.filter_sublist,?_,?_,fun c hc => upper c (sub hc)⟩
    · exact fun {_} hc => by simpa using (List.mem_filter.mp hc).2
    exact fun {_} hc => List.mem_filter.mpr ⟨all (sub hc),by simpa using hc⟩
  refine ⟨w,valid,rfl,?_⟩
  intro f law a t ht
  have inside : t ⊆ z13 ++ z32 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl
    · exact fun {_} h => List.mem_append_left _ h
    exact fun {_} h => List.mem_append_right _ h
  have sub : project u.key a t ⊆ wheel u a := by
    intro c hc
    obtain ⟨mem,eq⟩ := List.mem_filter.mp hc
    exact List.mem_filter.mpr ⟨all (inside mem),eq⟩
  simp only [cost,w,wheel,commute]
  exact projection _ _ (nd.sublist List.filter_sublist) sub _ f law

end Zodiac.Pruning
