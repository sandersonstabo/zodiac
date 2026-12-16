import Zodiac.Inverse.Rank

namespace Zodiac.Inverse

open Rotation Runs Counting Window

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {a : Char} {i j n : Nat}

theorem instances : ∀ d ∈ pairs, d.1 < z32.length ∧ d.2 < z32.length ∧
    d.1 < d.2 ∧ atPos z32 d.1 = atPos z32 d.2 := by decide +kernel

theorem atIndex (hi : i < v.length) : atPos v i = v[i] := by
  simp [atPos,List.getD,List.getElem?_eq_getElem hi]

theorem aligned (hi : i < v.length) : atPos (v.map k) i = k v[i] := by
  rw [atIndex (by simpa),List.getElem_map]

theorem allPairs (hi : i < z32.length) (hj : j < z32.length) (lt : i < j) (eq : z32[i] = z32[j]) :
    (i,j) ∈ pairs := by
  have all : ∀ d ∈ List.range z32.length, ∀ f ∈ List.range z32.length,
      d < f → atPos z32 d = atPos z32 f → (d,f) ∈ pairs := by decide +kernel
  exact all _ (List.mem_range.mpr hi) _ (List.mem_range.mpr hj) lt
    (by rw [atIndex hi,atIndex hj,eq])

theorem tripleFree (v : Word) (h : sparse v) (k : Key Char) (a : Char) :
    sparse (project k a v) := by
  intro i j u hi hj hu ij ju e f
  obtain ⟨x,hx,_,xi,xe⟩ := source hi
  obtain ⟨y,hy,_,yj,ye⟩ := source hj
  obtain ⟨z,hz,_,zu,ze⟩ := source hu
  exact h x y z hx hy hz (reflected ij xi yj) (reflected ju yj zu)
    (by rw [xe,e,ye]) (by rw [ye,f,ze])

theorem sparseLong : sparse z32 := by
  intro i j u hi hj hu ij ju e f
  have one := allPairs hi hj ij e
  have two := allPairs hj hu ju f
  simp [pairs] at one two
  omega

theorem cycleIff (k : Key Char) (p : SizeProfile) :
    (∀ a, steps (project k a z32) (p a)) ↔ cycles p (z32.map k) := by
  constructor
  · intro h d hd
    obtain ⟨hi,hj,lt,eq⟩ := instances d hd
    rw [atIndex hi,atIndex hj] at eq
    dsimp only
    rw [aligned hi,← rankCount,← rankCount]
    obtain ⟨b,be⟩ := atRank (k := k) hi rfl
    obtain ⟨c,ce⟩ := atRank (k := k) hj (congrArg k eq.symm)
    exact h _ _ _ b c (strictlyOrdered hi rfl lt) (be.trans (eq.trans ce.symm))
  intro h a i j hi hj lt eq
  obtain ⟨x,hx,ka,xi,xe⟩ := source hi
  obtain ⟨y,hy,_,yj,ye⟩ := source hj
  have d := allPairs hx hy (reflected lt xi yj) (by rw [xe,ye,eq])
  have gap := h _ d
  dsimp only at gap
  rwa [aligned hx,ka,← rankCount,← rankCount,xi,yj] at gap

theorem markOrder (k : Key Char) : copiesAgree (z32.map k) := by
  refine ⟨by rw [List.length_map]; rfl,?_⟩
  intro d hd
  obtain ⟨hi,hj,_,eq⟩ := instances d hd
  rw [atIndex hi,atIndex hj] at eq
  rw [aligned hi,aligned hj,eq]

end Zodiac.Inverse
