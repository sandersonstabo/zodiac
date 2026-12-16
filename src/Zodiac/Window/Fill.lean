import Zodiac.Window.Residual

namespace Zodiac.Window

open Rotation Runs Counting

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {x v : Word}

open Marginal.Coincidence (room board)

variable {r : Word} {l f : Key Char} {q : SizeProfile}

def merge (k f : Key Char) (r : Word) : Key Char :=
  fun s => if k s ∈ r then k s else f s

theorem onArea : (space extend k r).map (merge k f r) = (space extend k r).map f := by
  apply List.map_congr_left
  intro a ha
  exact ite_eq_right (area.mp ha).2

theorem commonLetter (filled : fillable f r (space extend k r) p)
    {a : Char} (mem : a ∈ r) (y : Word) (sub : y ⊆ board) :
    project (merge k f r) a y = project k a y := by
  apply List.filter_congr
  intro b hb
  by_cases h : k b ∈ r
  · simp [merge,h]
  have fresh := filled.2 b (area.mpr ⟨sub hb,h⟩)
  have kn : k b ≠ a := fun eq => h (eq.symm ▸ mem)
  have fn : f b ≠ a := fun eq => fresh (eq.symm ▸ mem)
  simp [merge,h,kn,fn]

theorem keep (filled : fillable f r (space extend k r) p)
    (lock : pack k r q) (maxq : ∀ a, q a ≤ 7) (little : ∀ a, p a ≤ q a)
    (short : simple (merge k f r)) : fits (merge k f r) q := by
  intro a
  by_cases h : a ∈ r
  · have one : z13.eraseDups ⊆ board := by decide +kernel
    have two : z32 ⊆ board := by decide +kernel
    rw [commonLetter filled h _ one,commonLetter filled h _ two]
    exact lock.2.2.2 a h
  have free (d : Char) (hd : d ∈ "C9O".toList) : merge k f r d ≠ a := by
    have sub : "C9O".toList ⊆ "C9OA".toList := by decide +kernel
    have force := lock.2.2.1 _ (sub hd)
    simp only [merge,ite_eq_left force]
    exact fun eq => h (eq ▸ force)
  have lim : ((space extend k r).map (merge k f r)).count a ≤ q a := by
    rw [onArea]
    have m := filled.1.2 a
    rw [residual,ite_eq_right h] at m
    exact Nat.le_trans m (little a)
  apply openLetter short free _ lim (Nat.le_trans (maxq a) (by decide +kernel))
  intro c hc eq
  apply area.mpr
  refine ⟨(show spanSigns ⊆ board by decide +kernel) hc,?_⟩
  intro mem
  rw [merge,ite_eq_left mem] at eq
  exact h (eq ▸ mem)

theorem complete {q' : SizeProfile} (hp : between pad p) (hq : between pad q) (hq' : between pad q')
    (little : ∀ a, p a ≤ q a) (little' : ∀ a, p a ≤ q' a)
    (b : basic pad extend (signs.map k)) (agree : shares extend k l)
    (pl : pack l r p) (ql : pack l r q) (ql' : pack l r q') :
    ∃ u, witness u extend (z13.map k) ∧ fits u q ∧ fits u q' ∧
      (∀ s ∈ "C9O".toList, u s = l s) := by
  have pre : basic pad extend (signs.map l) := agree.1.symm ▸ b
  obtain ⟨f,same,filled⟩ := reserve hp (startsRoom hp pre agree.2) pl
  let t := merge l f r
  have retainAll (s : Char) (hs : s ∈ anchor extend) : t s = l s := by
    by_cases h : l s ∈ r
    · exact ite_eq_left h
    exact (ite_eq_right h).trans (same s (awayIff.mpr ⟨hs,h⟩))
  have fixedC : t 'C' = l 'C' := ite_eq_left (pl.2.2.1 _ (by decide +kernel))
  have overlap : holdsStart extend t := by
    have u (s : Char) (hs : s ∈ "AN0KLP".toList) : t s = l s :=
      retainAll s ((show "AN0KLP".toList ⊆ anchor extend by cases extend <;> decide +kernel) hs)
    obtain ⟨a,n,o,w⟩ := agree.2
    refine ⟨fixedC.trans (a.trans (u 'A' (by decide +kernel)).symm),
      (u 'L' (by decide +kernel)).trans (n.trans (u 'N' (by decide +kernel)).symm),
      (u 'P' (by decide +kernel)).trans (o.trans (u '0' (by decide +kernel)).symm),?_⟩
    intro ex
    exact (retainAll 'W' (by rw [ex]; decide +kernel)).trans
      ((w ex).trans (u 'K' (by decide +kernel)).symm)
  have start : signs.map t = signs.map k :=
    (List.map_congr_left fun s hs => retainAll s ((trimmed extend).2.2 hs)).trans agree.1
  have old : z13.map t = z13.map k :=
    List.map_inj_left.mpr fun s hs => List.map_inj_left.mp start s ((signsSeen _).mpr hs)
  have distinct : simple t := simpleOf (by rw [start]; exact b.2.1)
  have typed : alphabetic t := by
    intro c hc
    by_cases h : l c ∈ r
    · rw [show t c = l c from ite_eq_left h]
      exact pl.2.1 h
    have mem : c ∈ space extend l r := area.mpr ⟨(outer c).mpr hc,h⟩
    rw [show t c = f c from ite_eq_right h]
    exact filled.1.1 (List.mem_map.mpr ⟨c,mem,rfl⟩)
  exact ⟨t,⟨typed,distinct,makesRun overlap,old⟩,
    keep filled ql hq.2 little distinct,keep filled ql' hq'.2 little' distinct,
    fun s hs => ite_eq_left (pl.2.2.1 _ ((show "C9O".toList ⊆ "C9OA".toList by decide +kernel) hs))⟩

end Zodiac.Window
