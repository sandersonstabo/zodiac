import Zodiac.Completion.Draft

namespace Zodiac.Completion

open Misprint Rotation

variable {p : Placement} {a n u v : Char} {k g : Key Char}

structure Left (p : Placement) (g k : Key Char) (a n u v : Char) : Prop where
  pair : Pair p g k u v
  inA : a ∈ observed
  inN : n ∈ observed
  keyA : k 'A' = 'A'
  keyM : k 'M' = 'N'
  keyZ : k 'z' = 'R'
  keyU : k '[' = 'U'
  keyZero : k '0' = 'E'
  keyFirst : k a = 'A'
  keyLast : k n = 'N'
  cycleA : Common ['A',a] (Stream p g 'A')
  cycleN : Common ['M',n] (Stream p g 'N')
  cycleZ : Common ['z'] (Stream p g 'R')
  cycleU : Common ['['] (Stream p g 'U')
  cycleL : Common ['E'] (Stream p g 'L')
  cycleD : Common ['K'] (Stream p g 'D')
  cycleE : Common ['0','0','0'] (Stream p g 'E')

theorem makeLeft (ok : possible p) (t : Test p g) : ∃ k a n u v, Left p g k a n u v := by
  obtain ⟨k,u,v,both⟩ := pairOf ok t
  obtain ⟨a0,n0,u0,r0,l0,_⟩ := facts _ (survivor ok)
  have ha := represented (List.mem_map.mpr ⟨22,by decide,a0⟩) t.anchorA
  have hn := represented (List.mem_map.mpr ⟨23,by decide,n0⟩) t.anchorN
  have hu := represented (List.mem_map.mpr ⟨21,by decide,u0⟩) t.anchorU
  have hr := represented (List.mem_map.mpr ⟨42,by decide,r0⟩) t.anchorR
  obtain ⟨a,seenA,goodA⟩ := twoStart (t.follows _) ha
  obtain ⟨n,seenN,goodN⟩ := twoStart (t.follows _) hn
  have e := singleE (permitted ok) t.only
  have he : '0' ∈ Stream p g 'E' := by simp [e]
  refine ⟨k,a,n,u,v,both,stockOfStream ok seenA,stockOfStream ok seenN,
    onStream both.ready ha,onStream both.ready hn,onStream both.ready hr,
    onStream both.ready hu,onStream both.ready he,onStream both.ready seenA,onStream both.ready seenN,
    goodA,goodN,oneStart (t.follows _) hr,oneStart (t.follows _) hu,?_,
    Freedom.shortCommon (by decide) t.d,?_⟩
  · apply startOrShort (t.follows _)
    by_cases no : p.2 = 23
    · exact .inr (t.l no)
    · exact .inl (represented (List.mem_map.mpr ⟨40,by decide,l0 no⟩) (t.anchorL no))
  · rw [e]
    exact ⟨['0'],by decide,⟨3,[],[],rfl⟩,⟨1,[],[],rfl⟩⟩

theorem readName (left : Left p g k a n u v) :
    ∀ s ∈ name, k (draft p a n u v s.1) = s.2 := by
  have values : name = [(1,'A'),(2,'L'),(3,'F'),(4,'R'),(5,'E'),(6,'D'),(7,'E'),(8,'N'),
      (9,'E'),(10,'U'),(11,'M'),(12,'A'),(13,'N')] := by decide
  rw [values]
  simp [draft,left.keyA,left.keyM,left.keyZ,left.keyU,left.keyZero,left.keyFirst,left.keyLast,
    left.pair.ready.ell,left.pair.ready.delta,left.pair.eff,left.pair.em]

end Zodiac.Completion
