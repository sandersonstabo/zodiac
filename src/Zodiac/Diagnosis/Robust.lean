import Zodiac.Diagnosis.Relations

namespace Zodiac.Diagnosis

open Rotation Controls Overlap

set_option maxRecDepth 32768
set_option maxHeartbeats 108000000
set_option synthInstance.maxSize 2048

variable {α : Type} [DecidableEq α] {k : Key α} {u v w x y z : Word} {i j n : Nat} {a b c : Char}

theorem same {d : Code} {k : Key Char} (e : agree d x y k) (g : joint x y k) :
    joint x y (decode d) := by
  have part (v : Word) (q : v.map k = v.map (decode d)) (a : Char) :
      project (decode d) a v = project k a v := by
    apply List.filter_congr
    intro c p
    rw [List.map_inj_left.mp q c p]
  intro a
  rw [part x e.1,part y e.2]
  exact g _

theorem restrict (t : joint x y k) (eq : ∀ c ∈ w, k c = k a) :
    Common (retain w x) (retain w y) := by
  have erase (v : Word) : retain w (project k (k a) v) = retain w v := by
    unfold retain project
    rw [List.filter_filter]
    apply List.filter_congr
    intro c _
    by_cases h : c ∈ w
    · simp [h,eq c h]
    simp [h]
  rw [← erase x,← erase y]
  exact filter_common _ (t _)

theorem blocks (d : Code) : ∀ p ∈ locations d, loose d p.1 p.2 = false →
    ∃ r ∈ witnesses d, block d (sample d p.1) (window d p.2) r := by
  cases d <;> decide +kernel

theorem robust : Robust := by
  unfold Robust forced
  rw [found,found,found]
  refine ⟨?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro d i j s l y sub k e h
  have t : (i,j) ∈ locations d := found d ▸ (listPair d i j).mpr s
  obtain ⟨⟨a,b⟩,_,ne,_,seen,eq,con⟩ := blocks d _ t l
  have r : b ∈ sample d i ∨ b ∈ y := (List.mem_append.mp seen).imp_right (fun m => sub m)
  have q := restrict (a:=a) (w:=[a,b]) (same e h) (by simp [show decode d a = decode d b from eq])
  exact ne (doubled q (.inl con) (by simpa [retain] using r)).symm

theorem intact (h : excision y z) : y ⊆ z := by
  rcases h with rfl|⟨n,p,r,rfl⟩
  · exact List.Subset.refl _
  intro c m
  have t := List.take_append_drop (n+1) y
  rw [List.take_succ_eq_append_getElem p] at t
  rw [List.eraseIdx_eq_take_drop_succ]
  by_cases e : c = y[n]
  · subst c
    have u := congrArg (List.count y[n]) t
    rw [List.count_append,List.count_append] at u
    simp at u
    rw [← List.count_pos_iff,List.count_append]
    omega
  have b : c ∈ y.take n ++ [y[n]] ++ y.drop (n+1) := t.symm ▸ m
  simpa only [List.mem_append,List.mem_singleton,e,or_false] using b

end Zodiac.Diagnosis
