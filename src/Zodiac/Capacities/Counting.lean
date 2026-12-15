import Zodiac.Capacities.Order

namespace Zodiac.Capacities

open Rotation Counting Inventory

def put (f : Assignment) (g : Word) (a : Letter) : Assignment := fun h => if h = g then a else f h

variable {q : Profile} {p : Pattern} {g : Word} {f : Assignment} {a : Letter}

theorem add (fresh : g ∉ p) (good : Good q p f) (free : available q p g f a) :
    Good q (g::p) (put f g a) := by
  obtain ⟨legal,inj,none⟩ := good
  obtain ⟨ha,no⟩ := free
  unfold Good put
  simp only [List.mem_cons]
  grind

theorem remove (fresh : g ∉ p) (good : Good q (g::p) f) :
    Good q p (put f g 0) ∧ available q p g (put f g 0) (f g) := by
  obtain ⟨legal,inj,none⟩ := good
  unfold Good put available
  grind

theorem restore (fresh : g ∉ p) (good : Good q p f) (a : Letter) :
    put (put f g a) g 0 = f := by
  funext h
  by_cases e : h = g
  · subst h; simp [put,good.2.2 _ fresh]
  · simp [put,e]

def value (q : Profile) : Pattern → Nat
  | [] => 1
  | g :: tail => value q tail * ((domain q g).length - tail.countP (inside q g))

theorem cardinality (q : Profile) (p : Pattern) (d : p.Nodup)
    (ord : p.Pairwise (fun g h => before g h = true)) :
    Size (Good q p) (value q p) := by
  induction p with
  | nil =>
    change Size (Good q []) 1
    apply (Size.single (fun _ : Word => (0 : Letter))).transport
    intro f
    constructor
    · rintro rfl; simp [Good]
    · intro h; funext g;exact (h.2.2 g (by simp)).symm
  | cons g p ih =>
    obtain ⟨fresh,uniq⟩ := List.nodup_cons.mp d
    obtain ⟨ord,tail⟩ := List.pairwise_cons.mp ord
    obtain ⟨fs,nd,len,all⟩ := ih uniq tail
    let assignment := fun (f u : Assignment) => ∃ a, available q p g f a ∧ put f g a = u
    have per : ∀ f ∈ fs, Size (assignment f) ((domain q g).length - p.countP (inside q g)) := by
      intro f hf
      apply (leftOver uniq ord ((all f).mp hf)).image (put f g)
      intro a _ b _ eq
      simpa [put] using congrFun eq g
    have count := Size.constant nd assignment per (by
      rintro f hf k hk _ ⟨a,_,rfl⟩ ⟨b,_,eq⟩
      have he := congrArg (fun u => put u g 0) eq
      change put (put k g b) g 0 = put (put f g a) g 0 at he
      rw [restore fresh ((all k).mp hk),restore fresh ((all f).mp hf)] at he
      exact he.symm)
    rw [len,← value] at count
    apply count.transport
    intro u
    constructor
    · rintro ⟨f,hf,a,ha,rfl⟩
      exact add fresh ((all f).mp hf) ha
    · intro h
      have pair := remove fresh h
      refine ⟨_,(all _).mpr pair.1,u g,pair.2,?_⟩
      funext x
      by_cases e : x = g <;> simp [put,e]

def amount (q : Profile) (p : Pattern) := value q (arrange p)

theorem counts (q : Profile) (p : Pattern) (d : p.Nodup) :
    Size (Good q p) (amount q p) := by
  have h := (permuted p).nodup_iff.mpr d
  exact (cardinality _ _ h (ordered p)).transport (canonical q p)

end Zodiac.Capacities
