import Zodiac.Diagnosis.Witnesses

namespace Zodiac.Diagnosis

open Rotation Controls Overlap

set_option maxRecDepth 32768
set_option maxHeartbeats 108000000
set_option synthInstance.maxSize 2048

variable {α : Type} [DecidableEq α] {k : Key α} {u v w x y z : Word} {i j n : Nat} {a b c : Char}

theorem flip (h : joint x y k) : joint y x k := by
  intro a
  obtain ⟨w,d,u,v⟩ := h a
  exact ⟨w,d,v,u⟩

theorem opposite (h : joint x y k) : joint x.reverse y.reverse k := by
  intro a
  simpa only [project,List.filter_reverse] using Interior.reverseCommon (h a)

theorem three {k : Key Char} (t : joint x y k) (v : triple k x y a b c) : False := by
  obtain ⟨ne,e,g,u,s,q⟩ := v
  have h := restrict (w:=[a,b,c]) (a:=a) t (by simp [e.symm,g.symm])
  rw [u,← q] at h
  obtain ⟨f,m,n⟩ := common_walk h
  exact ne (m.1.symm.trans n.1)

theorem excludes {k : Key Char} (g : denies k x y) : ¬ joint x y k := by
  intro h
  rcases g with p|p|p|p|p|p|p
  · exact collision h p
  · exact collision h p
  · exact collision h p
  · exact collision h p
  · exact three h p
  · exact three (opposite h) p
  exact three h p

theorem sites : ∀ p ∈ casesOf,
    separate p.left p.right = true ∧ matchesShape p.long = true ∧
    five p.short p.long = true ∧ p.site < p.long.length ∧
    p.long.count (p.long.getD p.site ' ') = 2 ∧
    (fits p.letter p.short (p.changed p.site) ∨ fits p.letter (p.changed p.site) p.short) ∧
    denies p.letter p.short p.long ∧
    ∀ i ∈ List.range p.long.length, i ≠ p.site → denies p.letter p.short (p.changed i) := by
  decide +kernel

theorem applies {k : Key Char} {p : Case}
    (a : p.short.map k = p.short.map p.letter) (b : y.map k = y.map p.letter) :
    joint p.short y k ↔ joint p.short y p.letter := by
  constructor
  · exact same (d:=p.d) ⟨a,b⟩
  intro h c
  have m (z : Word) (s : z.map k = z.map p.letter) : project k c z = project p.letter c z := by
    apply List.filter_congr
    intro r v
    rw [List.map_inj_left.mp s r v]
  rw [m _ a,m _ b]
  exact h c

theorem falsePositive : FalsePositive := by
  intro p h
  obtain ⟨a,b,c,q,r,t,g,e⟩ := sites p h
  refine ⟨a,b,c,q,r,?_⟩
  intro i k m n
  rw [applies (p:=p) m n]
  constructor
  · intro f
    by_cases v : i < p.long.length
    · exact Classical.byContradiction fun o => excludes (e _ (List.mem_range.mpr v) o) f
    rw [Case.changed,List.eraseIdx_of_length_le (Nat.le_of_not_gt v)] at f
    exact False.elim (excludes g f)
  rintro rfl
  exact t.elim solved (fun z => flip (solved z))

end Zodiac.Diagnosis
