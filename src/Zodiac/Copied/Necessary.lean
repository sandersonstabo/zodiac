import Zodiac.Copied.Impossible
import Zodiac.Copied.Checks

namespace Zodiac.Copied

open Rotation Runs Window Inverse
open Forward (Near clean fill edits)
open Whole (phrase masks guess)
open Exempt (value)

set_option maxRecDepth 32768
set_option maxHeartbeats 90000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {m u v w x y z : Word} {i j n : Nat} {a b c : Char}

theorem coordinate (w : works k z) :
    ∃ m ∈ masks (z.map k), z32.map k = fill m (guess m) ∧
      Location z32 z m ∧ ' ' ∈ m ∧ test (z.map k) m = true := by
  obtain ⟨n,g,t⟩ := w
  have r := Outside.invert n
  have a := Whole.listed g (readNear r k) (markOrder k)
  have c := Whole.seen a
  simp only [Whole.checked,Bool.and_eq_true] at c
  have u : clean (z.map k) := by simpa [clean] using c.1.1.1
  obtain ⟨m,v,h,b,e⟩ := encode r u
  have p : copiesAgree (fill m b) := e ▸ markOrder k
  have s : m ∈ masks (z.map k) := List.mem_filter.mpr ⟨v,Whole.good p⟩
  have d := List.all_eq_true.mp c.2 _ s
  have q := Whole.unique p d
  obtain ⟨j,jmem,l,_,_⟩ := of_decide_eq_true d
  have blank : ' ' ∈ m := by
    have size : m.length = 32 := by simpa [fill] using p.1
    have lim : ∀ i ∈ Whole.directions, i.1 < 32 := by decide +kernel
    have bnd : j.1 < m.length := size ▸ lim j jmem
    rw [atPos,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bnd,Option.getD_some] at l
    exact l ▸ List.getElem_mem bnd
  exact ⟨m,s,by rw [e,q],h,blank,List.all_eq_true.mp (checked _ a) m s⟩

theorem necessary : Necessary := by
  intro k z g
  obtain ⟨m,_,e,h,b,f⟩ := coordinate g
  simp only [test,List.contains_iff_mem,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,← e] at f
  have r := h b
  have u : changed z (m.idxOf ' ') := r.imp And.right And.right
  obtain ⟨⟨p,q⟩,t⟩ := f.2.resolve_left (impossible f.1 u g.2.2)
  rw [List.length_map] at t
  rcases r with ⟨_,d⟩|⟨l,_⟩
  · exact ⟨by rw [d,q,repaired],p⟩
  omega

end Zodiac.Copied
