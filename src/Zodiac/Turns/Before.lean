import Zodiac.Turns.Partition

namespace Zodiac.Turns

open Clues Covering Rotation Partial

theorem enter {w : Schedule} (h : CoversAll w) {a c : Char} (inBoth : c ∈ z13 ++ z32)
    (eq : w.key c = a) : c ∈ wheel w a :=
  List.mem_filter.mpr ⟨h.2.2.1 inBoth,decide_eq_true eq⟩

theorem before {w : Schedule} (ha : CoversAll w) (hz : w.key 'z' = 'N') (hm : w.key 'M' = 'N')
    (perfect : skips w 'N' z32 = 0) (turn : jump (wheel w 'N') 'z' 'M' = 0) :
    ∀ c ∈ z32.take 9, w.key c ≠ 'N' := by
  have shape : z32 = (z32.take 9 ++ ['M']) ++ z32.drop 10 := by decide +kernel
  let s := z32.take 9 ++ ['M']
  have sub : project w.key 'N' s ⊆ wheel w 'N' := by
    intro c hc
    obtain ⟨mem,letter⟩ := List.mem_filter.mp hc
    have h : c ∈ z32 := (congrArg (c ∈ ·) shape).mpr (List.mem_append_left _ mem)
    exact enter ha (List.mem_append_right _ h) (of_decide_eq_true letter)
  have off : 'z' ∉ project w.key 'N' s :=
    fun h => (by decide +kernel : 'z' ∉ z32.take 9 ++ ['M']) (List.mem_filter.mp h).1
  have ok : (gaps (wheel w 'N') (project w.key 'N' s)).sum = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply Nat.le_trans (monotone _ _ (project w.key 'N' (z32.drop 10)))
    have h : (gaps (wheel w 'N') (project w.key 'N' ((z32.take 9 ++ ['M']) ++ z32.drop 10))).sum = 0 :=
      (congrArg (fun s => skips w 'N' s = 0) shape).mp perfect
    unfold project at h
    rw [List.filter_append] at h
    exact Nat.le_of_eq h
  have ordered := increasing (enter ha (by decide +kernel) hz) _ sub off ok
  unfold project s at ordered
  rw [List.filter_append,List.pairwise_append] at ordered
  intro c hc key
  have lt := ordered.2.2 c (List.mem_filter.mpr ⟨hc,decide_eq_true key⟩)
    'M' (List.mem_filter.mpr ⟨by simp,decide_eq_true hm⟩)
  omega

theorem forbid {w : Schedule} {x y : Char} {p : Spot} (h : Exact w x y p)
    (cost : both skips w ≤ 4) (late : last p) :
    y ≠ 'N' ∧ p.2 ∈ [11,12,15,16,17,18] := by
  obtain ⟨ha,_,_,hn⟩ := group h
  obtain ⟨_,nn,_⟩ := fresh h
  obtain ⟨_,e,many,choice⟩ := late
  have n := nn.1
  have cap := allowance w
  have hz : w.key 'z' = 'N' := h.2.2.1 ('z','N') (List.mem_append_left _ (by decide +kernel))
  have hm : w.key 'M' = 'N' := h.2.2.1 ('M','N') (List.mem_append_left _ (by decide +kernel))
  have off := before h.1 hz hm (by omega) (by omega)
  have key : w.key '[' = y := h.2.2.1 ('[',y) (by simp [Anchors.span])
  have yN : y ≠ 'N' := key ▸ off '[' (by decide +kernel)
  refine ⟨yN,?_⟩
  rcases choice with j | bar | o | good
  · exact (off 'J' (by decide +kernel) (h.2.2.2 ('J','N') j)).elim
  · exact (off '|' (by decide +kernel) (h.2.2.2 ('|','N') bar)).elim
  · have fail := repeatForces (a := 'I') h.1 'E' 'O' (h.2.2.2 ('E','I') e)
      (by decide +kernel) (z32.take 14) ⟨z32.drop 14,(List.take_append_drop ..).symm⟩
      (by decide +kernel) (by decide +kernel) (h.2.2.2 ('O','I') o)
    omega
  exact good

theorem distinct {r : Word} {a b : Char} (ha : a ∈ r) (hb : b ∈ r) (ne : a ≠ b) :
    2 ≤ r.length := by
  have na := List.idxOf_lt_length_of_mem ha
  have nb := List.idxOf_lt_length_of_mem hb
  have eq := separate ha ne
  omega

theorem known {w : Schedule} {x y : Char} {p : Spot} (h : Exact w x y p) :
    w.key 'A' = 'A' ∧ w.key 'E' = x ∧ w.key 'N' = 'M' ∧ w.key 'z' = 'N' ∧
    w.key '0' = 'O' ∧ w.key 'K' = 'T' ∧ w.key 'M' = 'N' ∧ w.key '[' = y := by
  rcases h with ⟨_,_,q,_⟩
  exact ⟨q ('A','A') (List.mem_append_left _ (by decide +kernel)),
    q ('E',x) (by simp [Anchors.span]),q ('N','M') (List.mem_append_left _ (by decide +kernel)),
    q ('z','N') (List.mem_append_left _ (by decide +kernel)),q ('0','O') (List.mem_append_left _ (by decide +kernel)),
    q ('K','T') (List.mem_append_left _ (by decide +kernel)),q ('M','N') (List.mem_append_left _ (by decide +kernel)),
    q ('[',y) (by simp [Anchors.span])⟩

theorem noO {w : Schedule} {x y : Char} {p : Spot} (h : Exact w x y p)
    (cost : both skips w ≤ 4) (hi : x = 'I' ∨ y = 'I') : x ≠ 'O' ∧ y ≠ 'O' := by
  have cap := allowance w
  obtain ⟨a,n,_⟩ := limits w x y p h
  obtain ⟨kA,kE,kN,kz,k0,kK,kM,kh⟩ := known h
  have short : z13 = ['A','E','N','z','0','K','0','M','0','[','N','A','M'] := by decide +kernel
  have len := back (wheel w 'O') '0'
  have on := enter h.1 (by decide +kernel) k0
  have possible : skips w 'O' z13 ≤ 1 := by omega
  clear a n cap
  constructor
  · rintro rfl
    have yI : y = 'I' := hi.resolve_left (by decide +kernel)
    have two := distinct on (enter h.1 (by decide +kernel) kE) (by decide +kernel)
    simp [skips,project,short,kA,kE,kN,kz,k0,kK,kM,kh,yI,gaps] at possible
    omega
  rintro rfl
  have xI : x = 'I' := hi.resolve_right (by decide +kernel)
  have two := distinct on (enter h.1 (by decide +kernel) kh) (by decide +kernel)
  simp [skips,project,short,kA,kE,kN,kz,k0,kK,kM,kh,xI,gaps] at possible
  omega

end Zodiac.Turns
