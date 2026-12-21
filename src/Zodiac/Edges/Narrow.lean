import Zodiac.Edges.Sieve

namespace Zodiac.Edges

open Rotation Overlap Transfer Correction
open Inverse (atPos)
open LastRow (orient)
open Forward (Near fill change clean)
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000
set_option synthInstance.maxSize 4096

variable {w u v t x y z : Word} {a b c : Char} {k : Key Char} {i j n : Nat}
variable {e : Outer} {f : Inner} {g : Cuts} {m : Reading} {r : Action} {s : Char}

variable {τ : Trial} {p : Sites}

theorem reads (l : u.length = 32) (h : u.map k = fill (stamp (symbol τ)) b) (n : u[i]? = some a) :
    k a = change b (symbol τ i) := by
  have r := (List.getElem?_eq_some_iff.mp n).choose
  have t : i < 32 := by omega
  have e : atPos u i = a := by simp [atPos,List.getD_eq_getElem?_getD,n]
  have z := congrArg (fun v => atPos v i) h
  simpa only [Flips.atMap r,e,Whole.letter b (show i < (stamp (symbol τ)).length by rwa [size]),stamped t] using z

theorem admissible (h : marks p u) (m : u.map k = fill (stamp (symbol τ)) b) : compatible p τ := by
  obtain ⟨l,_,a,b,c,d,o,s⟩ := h
  exact ⟨Transfer.weak ((reads l m a).symm.trans (reads l m b)),
    Transfer.weak ((reads l m c).symm.trans (reads l m d)),
    Transfer.weak ((reads l m o).symm.trans (reads l m s))⟩

theorem extent (m : Reading) :
    (word m).length = (if m = .reduced then 31 else 32) ∧ clean (word m) := by
  cases m <;> unfold clean <;> decide +kernel

theorem found (h : i < bound r 32) : modified m r i ∈ edits m r :=
  List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩

theorem valid (s : m ≠ .spelling) (l : i < bound r 32) (h : y.length = 32)
    (a : matched r (word m) y i) : modified m r i ∈ pool := by
  refine List.mem_flatMap.mpr ⟨m,everyReading m,List.mem_cons.mpr (.inr ?_)⟩
  have n := (extent m).1
  have w : (word m).length = 31 ∨ (word m).length = 32 := by split at n <;> simp [n]
  cases r with
  | drop =>
    have q := a.1
    have eq : m = .reduced := by split at n <;> first | assumption | omega
    subst m
    exact found l
  | insert => have q := a.1; omega
  | replace =>
    have q := a.1
    have eq : m ≠ .reduced := by intro e; rw [ite_eq_left e] at n; omega
    cases m <;> first | contradiction | exact List.mem_append_left _ (found l)
  | swap =>
    have q := a.1
    have eq : m ≠ .reduced := by intro e; rw [ite_eq_left e] at n; omega
    cases m <;> first | contradiction | exact List.mem_append_right _ (found l)

theorem narrow (h : g ∈ gaps) (q : target m (layout e f g) v k) :
    ∃ τ ∈ frontier (places e g), ∃ b, accepts (layout e f g) m τ b v := by
  have a := sitesFor (e:=e) (f:=f) h
  obtain ⟨test,x⟩ := q
  have l : ((layout e f g).map k).length = 32 := by rw [List.length_map,a.1]
  by_cases same : layout e f g = v
  · subst v
    let τ : Trial := ⟨m,none⟩
    have o : τ ∈ pool := List.mem_flatMap.mpr ⟨m,everyReading m,List.mem_cons_self⟩
    have y : (layout e f g).map k = fill (stamp (symbol τ)) ' ' := by
      apply expansion l
      intro j _
      rw [inert,x]
      rfl
    exact ⟨_,managed h o (admissible a y),' ',rfl,(Forward.literal a.2.1 _).symm⟩
  split at test
  · contradiction
  rename_i s
  obtain d|⟨act,j,b,jl,r,p⟩ := align test a.2.1 k
  · contradiction
  rw [x] at p
  rw [a.1] at jl
  obtain ⟨c,t⟩ := coding p jl (extent m).2 l
  have y : (layout e f g).map k = fill (stamp (symbol (modified m act j))) c := t
  exact ⟨_,managed h (valid s jl l p) (admissible a y),b,rfl,r⟩

end Zodiac.Edges
