import Std

namespace Zodiac.Phrasing

abbrev Paths := List Nat

def combine (a b : Paths) := a.flatMap fun u => b.map fun v => u * v

def one (x y : Paths) (changesX changesY : Paths) :=
  1225 * (combine x y).sum + 3 * ((combine changesX y).sum + (combine x changesY).sum)

def Split : Prop :=
  ∀ x y u v : Paths, (combine x y).sum = x.sum * y.sum ∧
    one x y u v = 1225 * x.sum * y.sum + 3 * (u.sum * y.sum + x.sum * v.sum)

def NoInteraction : Prop :=
  ∀ a b c d : Paths, (combine a b).sum * (combine c d).sum =
    (combine a d).sum * (combine c b).sum

def Marginals : Prop :=
  ∀ x y u v : Paths,
    (v.sum = 100 * y.sum → one x y u v = (1525 * x.sum + 3 * u.sum) * y.sum) ∧
    (u.sum = 75 * x.sum → one x y u v = x.sum * (1450 * y.sum + 3 * v.sum))

end Zodiac.Phrasing
