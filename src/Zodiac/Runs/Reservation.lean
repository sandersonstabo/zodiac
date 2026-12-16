import Zodiac.Runs.ChoicesCount

namespace Zodiac.Runs

open Rotation Counting

variable {t : Trio} {c e z : Char}

theorem choice : c ∈ candidates t ↔ c ∈ active ∧ c ∉ triple t ++ ['L'] := by
  simp [candidates]

theorem saved : c ∈ stock t ↔ c ∈ reserved ∧ c ∉ triple t := by
  simp [stock]

def removed (x : Word) := ∃ t ∈ bases, unmerged t (stock t) x

theorem removedSize : Size removed 144 := by
  have cell (t : Trio) (ht : t ∈ bases) : Size (unmerged t (stock t)) 6 := by
    obtain ⟨-,-,nd,len,_⟩ := baseTable.2.2.2.2 t ht
    have count := unmergedSize t (stock t) nd
    rw [len] at count
    exact count
  have count := Size.constant baseTable.1 (fun t => unmerged t (stock t)) cell (by
    rintro a _ b _ _ ⟨e,_,z,_,_,rfl⟩ ⟨f,_,g,_,_,eq⟩
    exact (decodeSpell eq.symm).1)
  rw [baseTable.2.1] at count
  exact count

theorem removedPossible : ∀ x, removed x → possible x := by
  rintro _ ⟨t,ht,e,he,z,hz,ne,rfl⟩
  have sub := (baseTable.2.2.2.2 t ht).2.2.2.2.1
  exact ⟨_,_,_,(inBases _).mp ht,⟨sub he,sub hz,fun eq => (ne eq).elim⟩,rfl⟩

theorem retainedSize : Size retained 6600 := by
  apply (possibleSize.diff removedSize removedPossible).transport
  intro x
  constructor
  · rintro ⟨⟨t,e,z,ht,op,rfl⟩,no⟩
    refine ⟨t,e,z,ht,op,?_,rfl⟩
    rintro ⟨ne,he,hz⟩
    have outside {c : Char} (h : c ∈ candidates t) : c ∉ triple t :=
      fun mem => (choice.mp h).2 (List.mem_append_left _ mem)
    exact no ⟨t,(inBases _).mpr ht,e,saved.mpr ⟨he,outside op.1⟩,
      z,saved.mpr ⟨hz,outside op.2.1⟩,ne,rfl⟩
  rintro ⟨t,e,z,ht,op,none,rfl⟩
  refine ⟨⟨t,e,z,ht,op,rfl⟩,?_⟩
  rintro ⟨u,_,f,hf,g,hg,ne,eq⟩
  obtain ⟨rfl,rfl,rfl⟩ := decodeSpell eq
  exact none ⟨ne,(saved.mp hf).1,(saved.mp hg).1⟩

theorem expression {k : Key Char} (fix : locked k) :
    base (k 'A',k '0',k 'M') ∧ optionPair (k 'A',k '0',k 'M') (k 'E') (k 'z') ∧
      spell (k 'A',k '0',k 'M') (k 'E') (k 'z') = z13.map k := by
  obtain ⟨n,p,h,nd,s,used,merged⟩ := fix
  exact ⟨⟨nd,s⟩,⟨choice.mpr (used _ (by simp)),choice.mpr (used _ (by simp)),merged⟩,
    by simp [spell,z13,symbols,n,p,h]⟩

theorem fitCycling {k : Key Char} {p : SizeProfile} (h : fullFit k p) : Cycling k := by
  intro b
  obtain ⟨w,nd,_,u,v⟩ := h b
  exact ⟨w,nd,u,v⟩

theorem shortSide {k : Key Char} {p : SizeProfile} (h : fullFit k p) : shortFits k p := by
  intro b
  obtain ⟨w,nd,len,u,_⟩ := h b
  exact ⟨w,nd,len,u⟩

theorem implication {x : Word} {k j : Key Char} (a : matching k x) (b : matching j x)
    (h : fullFit k early) (g : fullFit j late) : locked k := by
  have y : shortFits k late := by
    intro c
    have eq : project k c z13 = project j c z13 := by
      apply List.filter_congr
      intro v mem
      rw [List.map_inj_left.mp (a.2.1.trans b.2.1.symm) v mem]
    rw [eq]
    exact shortSide g c
  obtain ⟨i,l,r⟩ := a.2.2
  exact (lastThree a.1 (fitCycling h) ⟨shortSide h,y⟩ r).2

theorem necessarySeparate {x : Word} (h : flexible x) : possible x := by
  obtain ⟨⟨_,a,h⟩,_,b,g⟩ := h
  obtain ⟨u,op,eq⟩ := expression (implication a b h g)
  exact ⟨_,_,_,u,op,eq.trans a.2.1⟩

end Zodiac.Runs
