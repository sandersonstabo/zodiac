import Zodiac.Forward.Divide

namespace Zodiac.Forward

open Rotation Runs Counting Window Inverse Terms
open Grammar (Expr choices term)

set_option maxRecDepth 8192
set_option maxHeartbeats 94000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend : Bool} {u v w x y z : Word} {i j n : Nat} {a b : Char}
variable {q p : Expr} {d : String}

def change (b c : Char) := if c = ' ' then b else c
def fill (u : Word) (b : Char) := u.map (change b)
def clean (u : Word) := ' ' ∉ u

def flip (c : Char) : Word → List Word
  | [] => []
  | d::w => [d::c::w]

def edits : Word → List Word
  | [] => [[],[' ']]
  | c::w => w :: (' '::w) :: (' '::c::w) :: flip c w ++ (edits w).map (c::·)

theorem literal (h : clean u) (a : Char) : fill u a = u := by
  refine List.map_congr_left (g:=id) ?_ |>.trans (List.map_id _)
  intro c hc
  have n : c ≠ ' ' := fun e => h (e ▸ hc)
  exact ite_eq_right n

theorem encode (h : Near u v) (n : clean u) :
    ∃ w ∈ edits u, ∃ a, v = fill w a := by
  induction h with
  | done => exact ⟨[],by decide +kernel,'A',rfl⟩
  | keep c g ih =>
    simp only [clean,List.mem_cons,not_or] at n
    obtain ⟨w,m,b,rfl⟩ := ih n.2
    refine ⟨c::w,?_,b,?_⟩
    · rw [edits]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩)
    unfold fill
    rw [List.map_cons,change,ite_eq_right (Ne.symm n.1)]
  | replace a b w =>
    refine ⟨' '::w,by simp [edits],b,?_⟩
    change b::w = b::fill w b
    rw [literal (u:=w) (fun h => n (by simp [h]))]
  | «omit» a w =>
    refine ⟨w,by simp [edits],'A',(literal (fun h => n (List.mem_cons_of_mem _ h)) _).symm⟩
  | add a w =>
    refine ⟨' '::w,?_,a,?_⟩
    · cases w <;> simp [edits]
    change a::w = a::fill w a
    rw [literal n]
  | reverse a b w =>
    refine ⟨b::a::w,by simp [edits,flip],'A',(literal ?_ _).symm⟩
    simp only [clean,List.mem_cons,not_or] at *
    exact ⟨n.2.1,n.1,n.2.2⟩

def testMask (w : Word) (i : Nat) :=
  ∀ j ∈ List.range w.length, atPos w j = ' ' ∨ atPos w j ∈ band false (atPos z32 (i+j))

instance (w : Word) (i : Nat) : Decidable (testMask w i) := by
  unfold testMask
  infer_instance

theorem maskOk (h : tests false (fill w a) i) : testMask w i := by
  intro j hj
  have t := List.mem_range.mp hj
  have b := h j (by simpa [fill])
  rw [fill,aligned t,change] at b
  rw [atPos,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem t,Option.getD_some]
  by_cases e : w[j] = ' '
  · exact .inl e
  exact .inr (by simpa [e] using b)

end Zodiac.Forward
