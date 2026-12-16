import Zodiac.Ends.Exchanges

namespace Zodiac.Ends

open Rotation Marginal Counting

def occurrences : Word := ['A','N','M']
def uniqueSigns : Word := ['E','z','K','[']
def normal : Word := ['A','E','N','K','M']

def restore : Word → Word → Word
  | [a,c,g],[b,d,f,h] => [a,b,c,d,'0',f,g,h]
  | _,_ => []

def withMarks : Word → Word
  | [a,b,c,f,g] => [a,b,c,'z','0',f,g,'[']
  | _ => []

def profiles :=
  (Ordering.arrangements 3 occurrences).flatMap fun x =>
    (Ordering.arrangements 4 uniqueSigns).map (restore x)

def marked := (Ordering.arrangements 5 normal).map withMarks

theorem eight {xs : Word} (h : xs.length = 8) :
    ∃ a b c d e f g k, xs = [a,b,c,d,e,f,g,k] := by
  cases xs with | nil => simp at h | cons a xs =>
  cases xs with | nil => simp at h | cons b xs =>
  cases xs with | nil => simp at h | cons c xs =>
  cases xs with | nil => simp at h | cons d xs =>
  cases xs with | nil => simp at h | cons e xs =>
  cases xs with | nil => simp at h | cons f xs =>
  cases xs with | nil => simp at h | cons g xs =>
  cases xs with | nil => simp at h | cons k xs =>
  have z : xs.length = 0 := by simpa using h
  rw [List.length_eq_zero_iff.mp z]
  exact ⟨a,b,c,d,e,f,g,k,rfl⟩

theorem counts (c : Char) (hc : c ∈ initial) :
    (z13.count c = 1 → c ∈ uniqueSigns) ∧ (z13.count c = 2 → c ∈ occurrences) ∧
    (z13.count c = 3 → c = '0') := by
  exact (by decide +kernel : ∀ x ∈ initial,
    (z13.count x = 1 → x ∈ uniqueSigns) ∧ (z13.count x = 2 → x ∈ occurrences) ∧
    (z13.count x = 3 → x = '0')) c hc

theorem profileShape (a b c d e f g k : Char) (h : profile [a,b,c,d,e,f,g,k]) :
    z13.count a = 2 ∧ z13.count b = 1 ∧ z13.count c = 2 ∧ z13.count d = 1 ∧
    z13.count e = 3 ∧ z13.count f = 1 ∧ z13.count g = 2 ∧ z13.count k = 1 := by
  have order : initial = ['A','E','N','z','0','K','M','['] := by decide +kernel
  simp [profile,order,List.zip] at h
  have p0 : z13.count 'A' = 2 := by decide +kernel
  have p1 : z13.count 'E' = 1 := by decide +kernel
  have p2 : z13.count 'N' = 2 := by decide +kernel
  have p3 : z13.count 'z' = 1 := by decide +kernel
  have p4 : z13.count '0' = 3 := by decide +kernel
  have p5 : z13.count 'K' = 1 := by decide +kernel
  have p6 : z13.count 'M' = 2 := by decide +kernel
  have p7 : z13.count '[' = 1 := by decide +kernel
  simpa [eq_comm,p0,p1,p2,p3,p4,p5,p6,p7] using h

theorem coverProfiles (s : Word) (h : legal s) (p : profile s) : s ∈ profiles := by
  obtain ⟨a,b,c,d,e,f,g,k,rfl⟩ := eight h.2.2
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hk⟩ := profileShape _ _ _ _ _ _ _ _ p
  have r := h.1
  have u := h.2.1
  simp only [List.cons_subset,List.nil_subset,and_true] at r
  obtain ⟨a1,b1,c1,d1,e1,f1,g1,k1⟩ := r
  have r0 := (counts e e1).2.2 he
  subst e
  refine List.mem_flatMap.mpr ⟨[a,c,g],(Ordering.listed _ _ (by decide +kernel) _).mpr ?_,
    List.mem_map.mpr ⟨[b,d,f,k],(Ordering.listed _ _ (by decide +kernel) _).mpr ?_,rfl⟩⟩
  · refine ⟨?_,?_,rfl⟩
    · simpa only [List.cons_subset,List.nil_subset,and_true] using
        And.intro ((counts a a1).2.1 ha) (And.intro ((counts c c1).2.1 hc) ((counts g g1).2.1 hg))
    · exact u.sublist (.cons_cons _ (.cons _ (.cons_cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ (.cons _ .slnil))))))))
  · refine ⟨?_,?_,rfl⟩
    · simpa only [List.cons_subset,List.nil_subset,and_true] using
        And.intro ((counts b b1).1 hb) (And.intro ((counts d d1).1 hd)
          (And.intro ((counts f f1).1 hf) ((counts k k1).1 hk)))
    · exact u.sublist (.cons _ (.cons_cons _ (.cons _ (.cons_cons _ (.cons _ (.cons_cons _ (.cons _ (.cons_cons _ .slnil))))))))

theorem coverMarks (s : Word) (h : legal s) (p : fixed s) : s ∈ marked := by
  obtain ⟨a,b,c,d,e,f,g,k,rfl⟩ := eight h.2.2
  have shape : d = 'z' ∧ e = '0' ∧ k = '[' := by
    have order : initial = ['A','E','N','z','0','K','M','['] := by decide +kernel
    simp only [fixed,order,List.zip,List.zipWith,List.all_cons,List.all_nil] at p
    have f0 : "z0[".toList.contains 'A' = false := by decide +kernel
    have f1 : "z0[".toList.contains 'E' = false := by decide +kernel
    have f2 : "z0[".toList.contains 'N' = false := by decide +kernel
    have f3 : "z0[".toList.contains 'z' = true := by decide +kernel
    have f4 : "z0[".toList.contains '0' = true := by decide +kernel
    have f5 : "z0[".toList.contains 'K' = false := by decide +kernel
    have f6 : "z0[".toList.contains 'M' = false := by decide +kernel
    have f7 : "z0[".toList.contains '[' = true := by decide +kernel
    simp only [f0,f1,f2,f3,f4,f5,f6,f7,Bool.not_true,Bool.not_false,Bool.true_or,
      Bool.false_or,Bool.true_and,Bool.and_true,Bool.and_eq_true,beq_iff_eq] at p
    exact ⟨p.1.symm,p.2.1.symm,p.2.2.symm⟩
  obtain ⟨rfl,rfl,rfl⟩ := shape
  have u := h.2.1
  have r := h.1
  refine List.mem_map.mpr ⟨[a,b,c,f,g],(Ordering.listed _ _ (by decide +kernel) _).mpr ⟨?_,?_,rfl⟩,rfl⟩
  · have valid : ∀ x ∈ initial, x ≠ 'z' → x ≠ '0' → x ≠ '[' → x ∈ normal := by decide +kernel
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at u
    simp only [List.cons_subset,List.nil_subset,and_true] at r ⊢
    refine ⟨valid a r.1 ?_ ?_ ?_,valid b r.2.1 ?_ ?_ ?_,valid c r.2.2.1 ?_ ?_ ?_,
      valid f r.2.2.2.2.2.1 ?_ ?_ ?_,valid g r.2.2.2.2.2.2.1 ?_ ?_ ?_⟩ <;> grind
  · exact u.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ (.cons _
       (.cons_cons _ (.cons_cons _ (.cons _ .slnil))))))))

end Zodiac.Ends
