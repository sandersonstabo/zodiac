import Zodiac.Competition.Products

namespace Zodiac.Competition

open Counting Partial

def letter (a : Char) : Graded Char := ⟨(· ∈ alphabet),fun x => tick x a⟩
def any : Graded Char := ⟨(· ∈ alphabet),fun _ => 0⟩

def one : Counts := ⟨1,25,0⟩
def all : Counts := ⟨26,0,0⟩

theorem capitalsCount : Size (· ∈ alphabet) 26 :=
  ⟨alphabet,by decide +kernel,by decide +kernel,fun _ => Iff.rfl⟩

theorem single {a : Char} (mem : a ∈ alphabet) : (letter a).summary one := by
  have part := capitalsCount.diff (Size.single a) (fun _ eq => eq ▸ mem)
  refine ⟨(Size.single a).transport ?_,part.transport ?_,Size.empty ?_⟩
  · intro x
    simp [Graded.grade,letter,tick,eq_comm]
    grind
  · intro x
    simp [Graded.grade,letter,tick,eq_comm]
  intro x
  simp [Graded.grade,letter,tick]
  grind

theorem arbitrary : any.summary all := by
  refine ⟨capitalsCount.transport ?_,Size.empty ?_,Size.empty ?_⟩ <;>
    intro x <;> simp [Graded.grade,any]

def circle (frozen : Bool) : Graded (Char × Char) :=
  ⟨fun t => t.1 ∈ alphabet ∧ t.2 ∈ alphabet,fun t => triple frozen t.1 t.2⟩

def oCount (frozen : Bool) : Counts := if frozen then ⟨1,50,625⟩ else ⟨1,75,600⟩

theorem square (frozen : Bool) : (circle frozen).summary (oCount frozen) := by
  have main := single (by decide +kernel : 'O' ∈ alphabet)
  have plain : (circle true).summary (oCount true) := by
    have eq : circle true = (letter 'O').prod (letter 'O') := by
      simp [circle,triple,Graded.prod,Graded.join,letter]
    rw [eq]
    exact together main main
  cases frozen
  · let diagonal (p : Char × Char) := (letter 'O').grade 1 p.1 ∧ p.1 = p.2
    have diag : Size diagonal 25 := by
      apply (main.2.1.image (fun x => (x,x)) (by intro a _ b _; simp)).transport
      rintro ⟨x,y⟩
      simp [diagonal]
      grind
    have localize (p : Char × Char) (d : diagonal p) : (circle true).grade 2 p := by
      simp [Graded.grade,diagonal,letter,tick] at d
      simp [Graded.grade,circle,triple,tick]
      grind
    have extra := plain.2.1.union diag (by
      intro p h d
      have c := (localize p d).2
      have o := h.2
      omega)
    have rest := plain.2.2.diff diag localize
    refine ⟨plain.1.transport ?_,extra.transport ?_,rest.transport ?_⟩ <;>
      rintro ⟨x,y⟩ <;> simp [Graded.grade,circle,triple,diagonal,letter,tick] <;> grind
  exact plain

end Zodiac.Competition
