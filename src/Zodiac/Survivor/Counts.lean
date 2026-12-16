import Zodiac.Survivor.Sufficient

namespace Zodiac.Survivor

open Rotation Runs Window Overlap
open Inverse (atPos)
open Visible (Triple)

set_option maxRecDepth 32768
set_option maxHeartbeats 72000000
set_option synthInstance.maxSize 4096

variable {w u v t x y : Word} {a b c : Char} {k : Key Char} {i j n : Nat} {d : Bool} {q : Triple}

theorem distinctRule (g : domain q) : simple (fill q) ↔ separate q := by
  have v : ∀ a ∈ adjacent, a ≠ 'U' ∧ a ≠ 'D' ∧ a ≠ 'I' := by decide +kernel
  have u : ∀ a ∈ unused, a ≠ 'U' ∧ a ≠ 'D' ∧ a ≠ 'I' ∧ a ≠ 'O' ∧ a ≠ 'Y' := by decide +kernel
  have r : ∀ a ∈ options, a ≠ 'O' ∧ a ≠ 'D' := by decide +kernel
  have hn := v _ g.1
  have ho := u _ g.2.1
  have hk := r _ g.2.2.1
  have hd := g.2.2.2
  rw [Copied.signList]
  change ['U',q.1,q.2.1,q.2.2,'D','I','O','Y'].Nodup ↔ _
  simp [separate]
  grind

theorem attained : Attained := by
  have h : domain ('B','J','K') := by unfold domain; decide +kernel
  refine ⟨by decide +kernel,by decide +kernel,?_,?_,witness,sufficient h (fun _ _ => rfl),?_⟩
  · exact ⟨true,("SEVENTYFOUR",true),by decide +kernel,"AND",by decide +kernel,
      ("EIGHT",true),by decide +kernel,rfl⟩
  · exact .keep 'S' (.keep 'E' (.keep 'V' (.keep 'E' (.keep 'N'
      (.replace 'T' 'C' "YFOURINCHESANDEIGHTRADIANS".toList)))))
  exact (distinctRule h).mpr (by unfold separate; decide +kernel)

def choices := Visible.grid adjacent (Visible.grid unused options)

instance (q : Triple) : Decidable (separate q) := by unfold separate; infer_instance

def codes (d : Bool) := choices.filter fun q =>
  decide (q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2 ∧ (d → separate q))

def emitted (x : Word) (q : Triple) := x.map (fill q)

def texts (x : Word) (d : Bool) := (codes d).map (emitted x)

theorem size (x : Word) (d : Bool) : (texts x d).length = if d then 1440 else 2200 := by
  rw [texts,List.length_map]
  cases d <;> decide +kernel

theorem nodup (m : x ∈ readings) (d : Bool) : (texts x d).Nodup := by
  have nd : choices.Nodup :=
    Visible.productOnce (by decide +kernel) (Visible.productOnce (by decide +kernel) (by decide +kernel))
  have v : (codes d).Nodup := List.Pairwise.filter _ nd
  apply Visible.mapped v
  intro i j h
  have mem : 'N' ∈ x ∧ '0' ∈ x ∧ 'K' ∈ x :=
    (by decide +kernel : ∀ w ∈ readings, 'N' ∈ w ∧ '0' ∈ w ∧ 'K' ∈ w) x m
  have t : ∀ c ∈ x, fill i c = fill j c := List.map_inj_left.mp h
  exact Prod.ext (t _ mem.1) (Prod.ext (t _ mem.2.1) (t _ mem.2.2))

theorem membership (d : Bool) (q : Triple) : q ∈ codes d ↔ domain q ∧ (d → separate q) := by
  obtain ⟨a,b,c⟩ := q
  simp only [codes,choices,domain,List.mem_filter,decide_eq_true_eq,Visible.productMember]
  grind

theorem includes (m : x ∈ readings) (d : Bool) (v : Word) : v ∈ texts x d ↔ reads x v d := by
  constructor
  · intro g
    obtain ⟨q,p,rfl⟩ := List.mem_map.mp g
    obtain ⟨a,s⟩ := (membership d q).mp p
    have t := sufficient (k:=fill q) a (fun _ _ => rfl)
    exact ⟨_,(robust _).mpr t,fun g => (distinctRule a).mpr (s g),rfl⟩
  rintro ⟨k,h,g,rfl⟩
  obtain ⟨a,c⟩ := (domains _).mp h
  have e : z13.map k = z13.map (fill (read k)) :=
    List.map_congr_left fun _ r => c _ (List.mem_append_left _ r)
  have u : x ⊆ z13 ++ z32 := (by decide +kernel : ∀ t ∈ readings, t ⊆ z13 ++ z32) _ m
  have t : d → separate (read k) := by
    intro b
    apply (distinctRule a).mp
    intro s sm f fm h
    apply g b s sm f fm
    rw [List.map_inj_left.mp e _ sm,List.map_inj_left.mp e _ fm]
    exact h
  exact List.mem_map.mpr ⟨_,(membership d _).mpr ⟨a,t⟩,List.map_congr_left fun _ h => (c _ (u h)).symm⟩

theorem counts : Counts := fun x m d => ⟨_,nodup m d,size x d,includes m d⟩

end Zodiac.Survivor
