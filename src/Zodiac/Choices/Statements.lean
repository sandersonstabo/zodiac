import Zodiac.Covering.Statements

namespace Zodiac.Choices

open Covering Counting

def groups : List (List Spot) :=
  [[(17,11),(18,11),(19,11)],[(14,21)],
   [(15,27),(16,27),(17,27),(18,27),(19,27),(20,27)],
   [(15,26),(16,26),(17,26),(18,26),(19,26)],
   [(15,25),(16,25),(17,25),(18,25)],
   [(15,7),(16,7),(17,7),(18,7),(19,7)],
   [(15,24),(16,24),(17,24)],
   [(10,17),(10,18),(10,19),(10,20)],
   [(15,23),(16,23)],[(12,19),(12,20)],[(18,12),(19,12)],
   [(23,3)],[(21,3)],[(24,8)],[(23,4)],[(10,23)],[(10,24)],
   [(21,4)],[(22,8)],[(10,25)],[(10,26)],[(10,27)]]

def Hits (gs : List (List Spot)) (ps : List Spot) := ∀ g ∈ gs, ∃ p ∈ g, p ∈ ps

def Family : Prop := ∀ ps : List Spot, ps ⊆ spots → ps.length = 22 →
  (Covers ps ↔ Hits groups ps)

def Optimum (f : Spot → Prop) :=
  ∃ ps : List Spot, ps.length = 22 ∧ Covers ps ∧ f = (· ∈ ps)

def Census : Prop := Size Optimum 172800

def mandatory : List Spot :=
  [(23,3),(21,3),(24,8),(23,4),(10,23),(10,24),
   (21,4),(22,8),(10,25),(10,26),(10,27)]

def Essential : Prop := ∀ p ∈ spots, (∀ ps, Covers ps → p ∈ ps) ↔ p ∈ mandatory

end Zodiac.Choices
