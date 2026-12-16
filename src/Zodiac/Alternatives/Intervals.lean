import Zodiac.Alternatives.Pins

namespace Zodiac.Alternatives

open Rotation Runs Counting Window Inverse Terms
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

def interval (i j : Nat) := (z32.take j).drop i
def deficit (p : SizeProfile) (l : Key Char) (d : Nat × Nat) :=
  let a := l (atPos z32 d.1)
  let w := (interval d.1 d.2).map l
  a ≠ ' ' → w.count a ≤ p a ∧ p a ≤ w.count a + w.count ' '

instance (p : SizeProfile) (l : Key Char) (d : Nat × Nat) : Decidable (deficit p l d) := by
  unfold deficit
  infer_instance

theorem actualGap (g : cycles p (z32.map k)) {d : Nat × Nat} (hd : d ∈ pairs) :
    let a := k (atPos z32 d.1)
    ((interval d.1 d.2).map k).count a = p a := by
  have less : ∀ t ∈ pairs, t.1 < t.2 ∧ t.2 < z32.length := by decide +kernel
  have bound := less d hd
  have h := g d hd
  have i : d.1 < z32.length := by omega
  have im : d.1 < (z32.map k).length := by simpa
  have e : atPos (z32.map k) d.1 = k (atPos z32 d.1) := by
    rw [Inverse.atIndex im,Inverse.atIndex i,List.getElem_map]
  dsimp only at h ⊢
  rw [e,← List.map_take,← List.map_take] at h
  have cat : z32.take d.2 = z32.take d.1 ++ interval d.1 d.2 := by
    have all := List.take_append_drop d.1 (z32.take d.2)
    rw [List.take_take,Nat.min_eq_left (by omega)] at all
    exact all.symm
  rw [cat,List.map_append,List.count_append] at h
  omega

theorem bounds (sub : includes l k) (a : Char) (ne : a ≠ ' ') (w : Word) :
    (w.map l).count a ≤ (w.map k).count a ∧
    (w.map k).count a ≤ (w.map l).count a + (w.map l).count ' ' := by
  induction w with
  | nil => simp
  | cons c rest ih =>
    simp only [List.map_cons,List.count_cons,beq_iff_eq]
    rcases sub c with off|on
    · rw [off]
      by_cases same : k c = a <;> simp [same,Ne.symm ne] <;> omega
    rw [on]
    omega

theorem covered (g : cycles p (z32.map k)) (sub : includes l k) :
    ∀ d ∈ pairs, deficit p l d := by
  intro d hd
  simp only [deficit]
  intro ne
  have eq := Or.resolve_left (sub _) ne
  have h := bounds sub _ ne (interval d.1 d.2)
  rw [eq,actualGap g hd] at h
  rwa [eq]

def budget (p : SizeProfile) (l : Key Char) :=
  let bills := visible l distinctSigns
  ∀ c ∈ bills.eraseDups, bills.count c ≤ p c

instance (p : SizeProfile) (l : Key Char) : Decidable (budget p l) := by
  unfold budget
  infer_instance

theorem affordable (h : includes l k) (w : witness k extend x) (f : fits k p)
    (bound : ∀ c, p c ≤ 7) : budget p l := by
  intro c _
  exact Nat.le_trans ((kept h distinctSigns).count_le c) (((fitsIff w.2.1 bound).mp f).2 c)

theorem individual (h : includes l k) (w : witness k extend x) : (visible l signs).Nodup :=
  (ndMap (f:=k) (xs:=signs) (by decide +kernel) (fun a ha b hb =>
    w.2.1 a ((signsSeen a).mp ha) b ((signsSeen b).mp hb))).sublist (kept h signs)

end Zodiac.Alternatives
