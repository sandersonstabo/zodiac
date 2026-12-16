import Zodiac.Runs.Profile

namespace Zodiac.Runs

open Rotation

variable {k : Key Char} {p : SizeProfile} {a : Char} {t : Nat}

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 2048

theorem repeatedDistance {w : Word} {u v : Char} (nd : w.Nodup) (ne : u ≠ v)
    (h : Fragment w [u,v,u]) : w.length = 2 := by
  have pair : [u,v] ⊆ w := by
    intro c hc
    exact mem_fragment h (by simp at hc; simp; grind)
  have distinct : [u,v].Nodup := by simp [ne]
  have low : 2 ≤ w.length := distinct.length_le_of_subset pair
  by_cases large : 3 ≤ w.length
  · obtain ⟨q,_,placed⟩ := Slots.phaseOf (by omega) h
    have bad := Slots.shortWord nd placed large
    simp at bad
  omega

theorem interruption (bound : t ≤ 13) (h : sized k p a t) : reset k a true t := by
  constructor
  · intro b ne
    obtain ⟨w,nd,_,y,r⟩ := h b
    rw [ite_eq_right ne] at r
    exact ⟨w,nd,r,y⟩
  obtain ⟨w,nd,_,y,r⟩ := h a
  rw [ite_eq_left rfl] at r
  exact ⟨bound,w,nd,r.1,r.2,y⟩

theorem covers {b : Char} {w : Word} (x : Fragment w (project k b z13))
    (y : Fragment w (project k b z32)) (c : Char) (seen : c ∈ z13 ++ z32) (eq : k c = b) : c ∈ w := by
  rcases List.mem_append.mp seen with u|v
  · exact mem_fragment x (by simp [project,u,eq])
  exact mem_fragment y (by simp [project,v,eq])

theorem twoFor (h : sized k p a t) {b : Char} (diff : b ≠ a)
    {u v : Char} (ne : u ≠ v) (hu : u ∈ z13 ++ z32) (hv : v ∈ z13 ++ z32)
    (one : k u = b) (two : k v = b) : 2 ≤ p b := by
  obtain ⟨w,_,len,y,x⟩ := h b
  rw [ite_eq_right diff] at x
  have incl : [u,v] ⊆ w := by
    intro c hc
    simp at hc
    obtain rfl|rfl := hc
    · exact covers x y _ hu one
    exact covers x y _ hv two
  have nd : [u,v].Nodup := by simp [ne]
  rw [← len]
  exact nd.length_le_of_subset incl

theorem needFive (h : sized k p (k '0') t)
    (cut : t = 5 ∨ t = 6) (r : run k 1 6 5) (pat : fivePattern k) : selected k p := by
  have e : k 'E' = k 'k' := r.2.2 0 (by decide)
  have n : k 'N' = k '[' := r.2.2 1 (by decide)
  have z : k 'z' = k 'A' := r.2.2 2 (by decide)
  have d : k '0' = k 'M' := r.2.2 3 (by decide)
  have f : k 'K' = k 'f' := r.2.2 4 (by decide)
  obtain ⟨-,ab,ac,ad,ae,bc,bd,cd,ce,de⟩ := pat
  have az : p (k 'A') = 2 := by
    obtain ⟨w,nd,len,_,x⟩ := h (k 'A')
    rw [ite_eq_right ad] at x
    have word : project k (k 'A') z13 = ['A','z','A'] := by
      simp [project,z13,symbols,z,← d,← n,Ne.symm ab,Ne.symm ac,Ne.symm ad,Ne.symm ae]
    rw [← len]
    exact repeatedDistance nd (by decide : 'A' ≠ 'z') (word ▸ x)
  have nh : p (k 'N') = 2 := by
    obtain ⟨w,nd,len,_,x⟩ := h (k 'N')
    rw [ite_eq_right cd] at x
    have word : project k (k 'N') z13 = ['N','[','N'] := by
      simp [project,z13,symbols,z,← d,← n,ac,bc,Ne.symm cd,Ne.symm ce]
    rw [← len]
    exact repeatedDistance nd (by decide : 'N' ≠ '[') (word ▸ x)
  have om : p (k '0') = 2 := by
    obtain ⟨w,nd,len,_,x⟩ := h (k '0')
    rw [ite_eq_left rfl] at x
    have word : project k (k '0') (z13.drop t) = ['0','M','0','M'] := by
      rcases cut with rfl|rfl <;> simp [project,z13,symbols,← d,← n,ad,cd,Ne.symm de]
    have frag : Fragment w ['0','M','0','M'] := word ▸ x.2
    obtain ⟨m,part⟩ := frag
    rw [← len]
    exact repeatedDistance nd (by decide : '0' ≠ 'M') ⟨m,List.IsInfix.trans ⟨[],['M'],rfl⟩ part⟩
  refine ⟨az,nh,om,twoFor h bd (by decide : 'E' ≠ 'k') (by decide +kernel) (by decide +kernel) rfl e.symm,
    twoFor h (Ne.symm de) (by decide : 'K' ≠ 'f') (by decide +kernel) (by decide +kernel) rfl f.symm,?_⟩
  intro eq
  obtain ⟨w,_,len,y,x⟩ := h (k 'E')
  rw [ite_eq_right bd] at x
  have c := covers x y
  have incl : ['E','k','K','f'] ⊆ w := by
    intro s mem
    apply c s
    · exact (by decide +kernel : ['E','k','K','f'] ⊆ z13 ++ z32) mem
    simp at mem
    grind
  have nd : ['E','k','K','f'].Nodup := by decide
  rw [← len]
  exact nd.length_le_of_subset incl

end Zodiac.Runs
