import Zodiac.Capacities.Numbers

namespace Zodiac.Capacities

set_option maxRecDepth 20480
set_option maxHeartbeats 50000000

theorem results : profiles.map (number false) = [129392640000,1181811642,77193696,1930448] ∧
    profiles.map (number true) = [128970316800,1179219690,76473480,1858524] := by
  decide +kernel

theorem census : Census := by
  have eq := results
  simp only [profiles,List.map_cons,List.map_nil,List.cons.injEq,and_true] at eq
  obtain ⟨⟨a,b,c,d⟩,e,f,g,h⟩ := eq
  rw [Census,← a,← b,← c,← d,← e,← f,← g,← h]
  exact ⟨computed _ _,computed _ _,computed _ _,computed _ _,
    computed _ _,computed _ _,computed _ _,computed _ _⟩

end Zodiac.Capacities
