import Zodiac.Correction.Certificates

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

def hit (u : Word) := u = Survivor.tape ∨ u ∈ alternatives

def site (v u : Word) := ∃ i, i ∈ [5,13] ∧
  (v = u.eraseIdx i ∨ ∃ c, c ≠ 'O' ∧ v = u.set i c)

theorem angle : Whole.phrase ninety :=
  ⟨true,("NINETY",true),by decide +kernel,"AND",by decide +kernel,
    ("AQUARTEROFA",false),by decide +kernel,rfl⟩

theorem plus : Whole.phrase seventyTwo :=
  ⟨true,("SEVENTYTWO",true),by decide +kernel,"PLUS",by decide +kernel,
    ("EIGHT",true),by decide +kernel,rfl⟩

theorem short : Whole.phrase reduced :=
  ⟨true,("SEVENTYTWO",true),by decide +kernel,"AND",by decide +kernel,
    ("EIGHT",true),by decide +kernel,rfl⟩

theorem different (m : named s b) (e : 'O' ∉ s.toList) : b ≠ 'O' := by
  intro d
  subst b
  exact (m.resolve_left e) (by decide +kernel : 'O' ∈ z13 ++ z32)

theorem realized (r : answer u v w) :
    hit u ∧ site v u ∧ Whole.phrase w ∧ ready v w := by
  rcases r with ⟨rfl,h⟩|⟨d,rfl,rfl⟩
  · refine ⟨.inl rfl,?_⟩
    rcases h with ⟨rfl,rfl⟩|⟨rfl,⟨b,m,rfl⟩|⟨b,m,rfl⟩⟩|⟨rfl,⟨b,m,rfl⟩|⟨b,m,rfl⟩⟩
    · exact ⟨⟨13,by simp,.inl rfl⟩,short,confirmed fifth⟩
    · exact ⟨⟨5,by simp,.inr ⟨b,different m (by decide),rfl⟩⟩,plus,covers m first⟩
    · exact ⟨⟨13,by simp,.inr ⟨b,different m (by decide),rfl⟩⟩,plus,covers m second⟩
    · exact ⟨⟨5,by simp,.inr ⟨b,different m (by decide),rfl⟩⟩,Survivor.attained.2.2.1,covers m third⟩
    exact ⟨⟨13,by simp,.inr ⟨b,different m (by decide),rfl⟩⟩,Survivor.attained.2.2.1,covers m fourth⟩
  exact ⟨.inr d,⟨13,by simp,.inr ⟨'|',by decide,rfl⟩⟩,angle,confirmed (sixth _ d)⟩

theorem placed (h : hit u) : ∃ i j, i < j ∧ j < 34 ∧ Flips.projected i j = u := by
  rcases h with rfl|h
  · exact ⟨0,1,by decide,by decide,Survivor.attained.1⟩
  have p : ∀ u ∈ alternatives, ∃ i ∈ [19,16,12,10], i < 21 ∧ Flips.projected i 21 = u := by
    decide +kernel
  obtain ⟨i,_,l,m⟩ := p _ h
  exact ⟨i,21,l,by decide,m⟩

theorem positions (h : hit u) (s : i ∈ [5,13]) : i < u.length ∧ atPos u i = 'O' := by
  have c : ∀ u ∈ Survivor.tape::alternatives, ∀ i ∈ [5,13], i < u.length ∧ atPos u i = 'O' := by
    decide +kernel
  exact c _ (List.mem_cons.mpr h) _ s

theorem dropped (l : i < u.length) : Near u (u.eraseIdx i) := by
  induction u generalizing i with
  | nil => simp at l
  | cons a u h =>
    cases i with
    | zero => exact .omit a _
    | succ i => exact .keep _ (h (by simpa using l))

theorem replaced (l : i < u.length) : Near u (u.set i b) := by
  induction u generalizing i with
  | nil => simp at l
  | cons a u h =>
    cases i with
    | zero => exact .replace a b _
    | succ i => exact .keep _ (h (by simpa using l))

theorem sufficient : Sufficient := by
  intro u v w r
  obtain ⟨h,⟨n,m,g⟩,p,k,t,e,f⟩ := realized r
  obtain ⟨i,j,l,s,b⟩ := placed h
  refine ⟨i,j,l,s,b,k,t,e,fun x d => ⟨?_,e.symm ▸ p,f _ d⟩⟩
  have z := (positions h m).1
  rcases g with rfl|⟨c,_,rfl⟩
  · exact dropped z
  exact replaced z

theorem exclusiveWhen (a : Necessary) : Exclusive := by
  intro i j l n x m k v
  dsimp only
  intro h
  obtain ⟨t,⟨s,e,r⟩,_⟩ := realized (a i j l n x m k v h)
  exact ⟨s,e,(positions t e).2,r⟩

end Zodiac.Correction
