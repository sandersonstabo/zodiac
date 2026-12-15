import Zodiac.Slots.Absence
import Zodiac.Misprint.UniqueLetter

namespace Zodiac.Misprint

open Rotation

variable {p : Placement} {f : Copy} {k : Key Char}

theorem recoverIndex {xs : List Nat} (nd : (xs.map f).Nodup) {i j : Nat}
    (hi : i ∈ xs) (hj : j ∈ xs) (eq : f i = f j) : i = j := by
  induction xs with
  | nil => contradiction
  | cons t ts ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp hi with rfl|ti
    · rcases List.mem_cons.mp hj with rfl|tj
      · rfl
      · exact False.elim (nd.1 (List.mem_map.mpr ⟨_,tj,eq.symm⟩))
    · rcases List.mem_cons.mp hj with rfl|tj
      · exact False.elim (nd.1 (List.mem_map.mpr ⟨_,ti,eq⟩))
      · exact ih nd.2 ti tj

theorem noRepeat (hp : layout p) (h : Realized p f k) {a l : Char}
    (missing : a ∈ ['N','K']) (seen : a ∈ short.map f) (key : k a = l) (ne : l ≠ 'E') :
    ¬Duplicate f k l := by
  have present : a ∈ project k l (short.map f) := List.mem_filter.mpr ⟨seen,decide_eq_true key⟩
  have absent : a ∉ project k l (long.map f) := by
    intro visible
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp (List.mem_filter.mp visible).1
    have diff : j ≠ 17+p.2 := fun same =>
      ne (key.symm.trans ((congrArg k eq.symm).trans ((onlyE p hp f k h j hj).mpr same)))
    have none : ∀ c ∈ ['N','K'], ∀ i ∈ long, original i ≠ c := by decide +kernel
    exact none a missing j hj ((intact hp h j hj diff).symm.trans eq)
  have nd := Slots.incomplete _ _ (h.1.2 l) a present absent
  rw [project,List.filter_map] at nd
  rintro ⟨i,hi,j,hj,diff,eq,kept⟩
  apply diff
  exact recoverIndex nd (List.mem_filter.mpr ⟨hi,decide_eq_true kept⟩)
    (List.mem_filter.mpr ⟨hj,decide_eq_true ((congrArg k eq.symm).trans kept)⟩) eq

theorem missingSigns : MissingSigns := by
  intro p hp f k h
  obtain ⟨a,ha,n,hn,m,hm,e,he,perm⟩ := support h.1 hp h.2
  have bounds := mem_long.mp (e_long hp)
  simp at ha hn hm he
  have d : f 6 = 'K' := originalCopy (i := 6) (by decide) (by simp [perm.mem_iff]; omega)
  have key : k 'K' = 'D' := d ▸ (shortLetters h.1 (6,'D') (by decide))
  refine ⟨noRepeat hp h (by decide) (List.mem_map.mpr ⟨6,by decide,d⟩) key (by decide),?_⟩
  rcases hn with rfl|rfl
  · right
    have g : f 11 = 'N' := originalCopy (i := 11) (by decide) (by simp [perm.mem_iff]; omega)
    have value : k 'N' = 'M' := g ▸ (shortLetters h.1 (11,'M') (by decide))
    exact noRepeat hp h (by decide) (List.mem_map.mpr ⟨11,by decide,g⟩) value (by decide)
  · left
    have g : f 3 = 'N' := originalCopy (i := 3) (by decide) (by simp [perm.mem_iff]; omega)
    have value : k 'N' = 'F' := g ▸ (shortLetters h.1 (3,'F') (by decide))
    exact noRepeat hp h (by decide) (List.mem_map.mpr ⟨3,by decide,g⟩) value (by decide)

end Zodiac.Misprint
