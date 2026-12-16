import Zodiac.Correction.Tests

namespace Zodiac.Correction

open Rotation Overlap Transfer
open Inverse (atPos)
open Forward (Near fill change clean edits)
open Local (menu joins text headText)
open Grammar (Expr)

set_option maxRecDepth 32768
set_option maxHeartbeats 120000000
set_option synthInstance.maxSize 4096

variable {w u v t x y z : Word} {a b c : Char} {k : Key Char} {i j n : Nat} {d : Bool}
variable {q r : Expr} {s : String} {p : Slot} {g : Record}
variable {act : Action} {b₀ : Char}

theorem cleared (a : Audited) (q : Whole.phrase w) (e : Near w v)
    (m : p ∈ slots) (t : agrees p v) : appears w = true := by
  obtain ⟨l,n,c⟩ := limit e m t
  obtain ⟨d,o,h,f,j,r,y,rfl⟩ := q
  have s := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (a d) _ h) _ j) _ y
  unfold text at *
  rw [List.length_append] at l n c
  simpa only [screen,l,n,decide_true,c,Bool.true_and,Bool.not_true,Bool.false_or] using s

theorem specific (h : appears w = true) (s : i < bound act 32)
    (l : y.length = 32) (r : matched act w y i) : permitted w act i = true := by
  cases act <;> simp only [matched] at r <;> simp only [bound] at s
  · have e := r.1
    have d : w.length = 31 := by omega
    simp [appears,d] at h
    exact h i s
  · have e := r.1
    have d : w.length = 33 := by omega
    simp [appears,d] at h
    exact h i s
  · have d := r.1.trans l
    simp [appears,d] at h
    exact h.1 i s
  · have d := r.1.trans l
    simp [appears,d] at h
    exact h.2 i s

theorem narrow (m : p ∈ slots) (n : g ∈ choices p) (z : agrees p y)
    (c : clean w) (h : appears w = true) (s : i < bound act 32)
    (r : matched act w y i) : approve w act i g = true := by
  have q := specific h s z.1 r
  obtain ⟨b,l⟩ := coding r s c z.1
  rw [l] at z
  obtain ⟨d,f⟩ := bounds m z
  simp only [permitted,checkedLookup d,Bool.not_true,Bool.false_or] at q
  have u := List.all_eq_true.mp q _ m
  rw [f,Bool.not_true,Bool.false_or] at u
  exact List.all_eq_true.mp u _ n

theorem casesOnly (a : Audited) (l : i < j) (n : j < 34) (s : x ∈ Survivor.readings)
    (h : admits (Flips.projected i j) v x k) :
    ∃ act r b, v = fill (repair (Flips.projected i j) act r) b ∧
      finalist (Flips.projected i j) (v.map k) act r := by
  obtain ⟨g,f,e⟩ := List.mem_map.mp (included l n).1
  rw [← e] at h ⊢
  obtain ⟨m,t⟩ := complete _ f
  have z := meet m t k
  obtain ⟨c,u⟩ := contains _ f
  obtain ⟨g₂,r,eq⟩ := List.mem_map.mp u
  have p : g₂ ∈ choices (slot g.1) :=
    List.mem_filter.mpr ⟨r,by simp [eq]⟩
  obtain ⟨q,d,joint⟩ := h
  obtain e'|⟨act,o,b,l',r',a'⟩ := align q c k
  · exact (exactResult i j l n (v.map k) d k (by rw [← e,e'])).elim
  have y := Copied.readNear (Outside.invert q) k
  have b' := verified checkedWords d y m z
  have clear : clean (v.map k) := by
    simp [solved] at b'
    simpa [clean] using b'.1.1
  rw [t.1] at l'
  have c' := narrow m p z clear (cleared a d y m z) l' a'
  simp only [approve,eq,Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq] at c'
  have hv := congrArg (List.map k) r'.symm
  rw [r'] at joint
  rcases c' with (⟨⟨a,b⟩,_,cl⟩|cl)|cl
  · exact (denyPair s hv joint cl).elim
  · exact (denyTriple s hv joint cl).elim
  exact ⟨_,_,_,r',cl⟩

end Zodiac.Correction
