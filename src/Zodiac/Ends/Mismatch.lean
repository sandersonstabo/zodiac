import Zodiac.Ends.Frame

namespace Zodiac.Ends

open Rotation

theorem distinctFirst (x : Word) : x.eraseDups.Nodup := by
  cases x with
  | nil => simp
  | cons c cs =>
    rw [List.eraseDups_cons,List.nodup_cons]
    refine ⟨?_,distinctFirst _⟩
    intro h
    have eq := (List.mem_filter.mp (List.mem_eraseDups.mp h)).2
    simp at eq
termination_by x.length
decreasing_by
  have bound := List.length_filter_le (fun b => !b == c) cs
  simp only [List.length_cons]
  omega

theorem inputOrder {x : Word} (h : x.Perm z13) : legal x.eraseDups := by
  have a : x.eraseDups ⊆ initial := fun _ hc =>
    List.mem_eraseDups.mpr (h.mem_iff.mp (List.mem_eraseDups.mp hc))
  have b : initial ⊆ x.eraseDups := fun _ hc =>
    List.mem_eraseDups.mpr (h.mem_iff.mpr (List.mem_eraseDups.mp hc))
  have nd := distinctFirst x
  have eq : x.eraseDups.length = initial.length :=
    Nat.le_antisymm (nd.length_le_of_subset a) ((distinctFirst z13).length_le_of_subset b)
  exact ⟨a,nd,eq.trans (by decide +kernel)⟩

theorem starts {x : Word} (h : firstLast x) :
    x.eraseDups.take 2 = "AE".toList := by
  have t : x.take 2 = ['A','E'] := h.1
  have ext := List.take_append_drop 2 x
  rw [t] at ext
  rw [←ext,List.cons_append,List.cons_append,List.nil_append,List.eraseDups_cons,
    List.filter_cons_of_pos (by decide +kernel),List.eraseDups_cons]
  rfl

theorem forced (s : Word) (h : legal s) (p : s.take 2 = "AE".toList)
    (k : predict s outgoing = outgoing) : s.drop 6 = "M[".toList := by
  obtain ⟨a,b,c,d,e,f,g,l,rfl⟩ := eight h.2.2
  change [a,b] = ['A','E'] at p
  obtain ⟨rfl,rfl⟩ := (show a = 'A' ∧ b = 'E' by simpa using p)
  have memA : outgoing.contains 'A' := by decide +kernel
  have memE : outgoing.contains 'E' := by decide +kernel
  conv at k => rhs; rw [show outgoing = ['[','A','M','E','z'] by decide +kernel]
  unfold predict project weave at k
  simp only [List.length_cons,List.length_nil,List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append] at k
  change [l,'A',g,'E',f,c,e,d].filter outgoing.contains = ['[','A','M','E','z'] at k
  by_cases hl : outgoing.contains l
  · rw [List.filter_cons_of_pos hl,List.filter_cons_of_pos memA] at k
    obtain ⟨rfl,rest⟩ := List.cons.inj k
    have rest := (List.cons.inj rest).2
    by_cases hg : outgoing.contains g
    · rw [List.filter_cons_of_pos hg] at rest
      rw [(List.cons.inj rest).1]
      rfl
    rw [List.filter_cons_of_neg hg,List.filter_cons_of_pos memE] at rest
    exact False.elim ((by decide +kernel : 'E' ≠ 'M') (List.cons.inj rest).1)
  rw [List.filter_cons_of_neg hl,List.filter_cons_of_pos memA] at k
  exact False.elim ((by decide +kernel : 'A' ≠ '[') (List.cons.inj k).1)

theorem departure {s : Word} (h : s.drop 6 = "M[".toList) :
    project s before ≠ incoming := by
  have eq : project s before = project (s.take 6) before ++ ['M'] := by
    have tail : project (s.drop 6) before = ['M'] := by rw [h]; decide +kernel
    rw [←tail,project,project,project,←List.filter_append,List.take_append_drop]
  intro same
  have last := congrArg List.getLast? (eq.symm.trans same)
  rw [List.getLast?_append] at last
  exact (by decide +kernel : some 'M' ≠ incoming.getLast?) last

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem mismatch : Mismatch := by
  intro x r h k
  have l := inputOrder h.1
  have a := starts (frame.2 x r h).1
  have b := forced _ l a k
  refine ⟨a,b,departure b,?_⟩
  constructor
  · intro f
    have w := (qualified _).mpr ⟨l,f,beq_iff_eq.mpr k⟩
    have fact : ∀ s ∈ winners, s.take 2 = "AE".toList → s.drop 6 = "M[".toList →
        project s before = "AENzKM".toList := by decide +kernel
    exact fact _ w a b
  · intro f
    rw [follows,f]
    decide +kernel

end Zodiac.Ends
